import OMAStatements.S_mo_486689

/- Crux: for every field k in universe u, the category whose objects are triples
(V, W, p : V →ₗ[k] Module.Dual k W) of u-small vector spaces and whose morphisms
(V, W, p) → (V', W', p') are pairs (a : V →ₗ[k] V', b : W' →ₗ[k] W)
satisfying p' (a v) w' = p v (b w') for every v : V and w' : W',
with composition given by composing the two components in their respective
directions, is abelian. -/

open CategoryTheory CategoryTheory.Limits
open Opposite
open OMA.S_mo_486689

universe u w v
namespace OMA.Pairing

noncomputable section

variable (k : Type u) [Field k]

private abbrev dual : (ModuleCat.{u} k)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k (Module.Dual k V.unop)
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id V := ModuleCat.hom_ext LinearMap.dualMap_id
  map_comp f g := by apply ModuleCat.hom_ext; rfl

private instance : (dual k).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    ext x y
    change x (f.unop.hom y + g.unop.hom y) = x (f.unop.hom y) + x (g.unop.hom y)
    exact x.map_add _ _

private def flip {V W : ModuleCat.{u} k} (p : V ⟶ (dual k).obj (op W)) :
    W ⟶ (dual k).obj (op V) :=
  ModuleCat.ofHom p.hom.flip

private theorem flip_flip {V W : ModuleCat.{u} k} (p : V ⟶ (dual k).obj (op W)) :
    flip k (flip k p) = p := by
  apply ModuleCat.hom_ext
  ext x y
  rfl

private def dualAdj : (dual k).rightOp ⊣ dual k :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun V W => {
      toFun := fun f => flip k f.unop
      invFun := fun f => (flip k f).op
      left_inv := fun f => Quiver.Hom.unop_inj (flip_flip k f.unop)
      right_inv := flip_flip k }
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply Quiver.Hom.unop_inj
      apply ModuleCat.hom_ext
      ext x y
      rfl
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply ModuleCat.hom_ext
      ext x y
      rfl }

private instance : (dual k).IsRightAdjoint := (dualAdj k).isRightAdjoint

private abbrev D := Comma (𝟭 (ModuleCat.{u} k)) (dual k)

private abbrev first : D k ⥤ ModuleCat.{u} k := Comma.fst _ _
private abbrev second : D k ⥤ (ModuleCat.{u} k)ᵒᵖ := Comma.snd _ _

private instance {J : Type w} [Category.{v} J] [HasLimitsOfShape J (ModuleCat.{u} k)]
    [HasLimitsOfShape J (ModuleCat.{u} k)ᵒᵖ] :
    PreservesLimitsOfShape J (first k) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit F (limit.isLimit (F ⋙ first k))
        (limit.isLimit (F ⋙ second k)))
      (limit.isLimit (F ⋙ first k))

private instance {J : Type w} [Category.{v} J] [HasLimitsOfShape J (ModuleCat.{u} k)]
    [HasLimitsOfShape J (ModuleCat.{u} k)ᵒᵖ] :
    PreservesLimitsOfShape J (second k) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit F (limit.isLimit (F ⋙ first k))
        (limit.isLimit (F ⋙ second k)))
      (limit.isLimit (F ⋙ second k))

private theorem comparison_map_isIso {A B : Type*} [Category A] [Category B]
    [HasZeroMorphisms A] [HasKernels A] [HasCokernels A] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms]
    [PreservesLimitsOfShape WalkingParallelPair F] [PreservesColimitsOfShape WalkingParallelPair F]
    {X Y : A} (f : X ⟶ Y) :
    IsIso (F.map (Abelian.coimageImageComparison f)) :=
  (Arrow.isIso_hom_iff_isIso_hom_of_isIso
    (Abelian.PreservesCoimageImageComparison.iso F f).hom).2 (by change IsIso (Abelian.coimageImageComparison (F.map f)); infer_instance)

-- The two projections preserve the comparison and jointly detect isomorphisms.
private theorem pairingAbelian : Nonempty (Abelian (D k)) := by
  letI (X Y : D k) (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    let g := Abelian.coimageImageComparison f
    haveI : IsIso g.left := comparison_map_isIso (first k) f
    haveI : IsIso g.right := comparison_map_isIso (second k) f
    exact (Comma.isoMk (asIso g.left) (asIso g.right) g.w).isIso_hom
  exact ⟨Abelian.ofCoimageImageComparisonIsIso⟩

private theorem pair_eq {X Y : D k} (f : X ⟶ Y) (v : X.left) (w : Y.right.unop) :
    Y.hom.hom (f.left.hom v) w = X.hom.hom v (f.right.unop.hom w) :=
  congrArg (fun p : X.left ⟶ (dual k).obj Y.right => p.hom v w) f.w

private def flipObj (X : D k) : D k where
  left := X.right.unop
  right := op X.left
  hom := flip k X.hom

private def transpose : D k ⥤ (D k)ᵒᵖ where
  obj X := op (flipObj k X)
  map {X Y} f := (show flipObj k Y ⟶ flipObj k X from {
    left := f.right.unop
    right := f.left.op
    w := by
      apply ModuleCat.hom_ext
      ext w v
      exact (pair_eq k f v w).symm }).op
  map_id X := Quiver.Hom.unop_inj (CommaMorphism.ext rfl rfl)
  map_comp f g := Quiver.Hom.unop_inj (CommaMorphism.ext rfl rfl)

private def doubleFlipIso (X : D k) : flipObj k (flipObj k X) ≅ X :=
  Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    change 𝟙 _ ≫ X.hom = flip k (flip k X.hom) ≫ (dual k).map (𝟙 _)
    simp [flip_flip])

private def selfDual : D k ≌ (D k)ᵒᵖ :=
  CategoryTheory.Equivalence.mk (transpose k) (transpose k).leftOp
    (NatIso.ofComponents (fun X => (doubleFlipIso k X).symm) (by
      intro X Y f
      apply CommaMorphism.ext
      · change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
        simp
      · change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right
        simp))
    (NatIso.ofComponents (fun X => (doubleFlipIso k X.unop).symm.op) (by
      intro X Y f
      apply Quiver.Hom.unop_inj
      apply CommaMorphism.ext
      · change 𝟙 _ ≫ f.unop.left = f.unop.left ≫ 𝟙 _
        simp
      · change 𝟙 _ ≫ f.unop.right = f.unop.right ≫ 𝟙 _
        simp))

private def discrete : ModuleCat.{u} k ⥤ D k where
  obj V := ⟨V, op ((dual k).obj (op V)), ModuleCat.ofHom (Module.Dual.eval k V)⟩
  map f := {
    left := f
    right := ((dual k).map f.op).op
    w := by apply ModuleCat.hom_ext; ext x y; rfl }
  map_id X := CommaMorphism.ext rfl (by simp)
  map_comp f g := CommaMorphism.ext rfl (Quiver.Hom.unop_inj (ModuleCat.hom_ext rfl))

private def pro : ProfiniteVect k ⥤ D k where
  obj V := ⟨(dual k).obj V, V, 𝟙 _⟩
  map f := ⟨(dual k).map f, f, by simp⟩
  map_id X := CommaMorphism.ext (by simp) rfl
  map_comp f g := CommaMorphism.ext (ModuleCat.hom_ext rfl) rfl

private def discreteFF : (discrete k).FullyFaithful where
  preimage f := f.left
  map_preimage f := by
    apply CommaMorphism.ext
    · rfl
    · apply Quiver.Hom.unop_inj
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      apply LinearMap.ext
      intro v
      exact pair_eq k f v w
  preimage_map f := rfl

private def proFF : (pro k).FullyFaithful where
  preimage f := f.right
  map_preimage f := by
    apply CommaMorphism.ext
    · change (dual k).map f.right = f.left
      have h := f.w.symm
      change 𝟙 _ ≫ (dual k).map f.right = f.left ≫ 𝟙 _ at h
      simpa only [Category.id_comp, Category.comp_id] using h
    · rfl
  preimage_map f := rfl

private def agree :
    (ModuleCat.isFG.{u} k).ι ⋙ discrete k ≅ finiteToProfinite k ⋙ pro k :=
  NatIso.ofComponents (fun V => by
    letI : Module.Finite k V := V.property
    refine Comma.isoMk (Module.evalEquiv k V).toModuleIso (Iso.refl _) ?_
    change (Module.evalEquiv k V).toModuleIso.hom ≫ 𝟙 _ =
      ModuleCat.ofHom (Module.Dual.eval k V) ≫
        (dual k).map (𝟙 (op (ModuleCat.of k (Module.Dual k V))))
    simp [LinearEquiv.toModuleIso])
    (by
      intro V W f
      apply CommaMorphism.ext
      · apply ModuleCat.hom_ext
        ext v w
        rfl
      · simp [discrete, pro, finiteToProfinite])

private theorem finite_of_iso {V : ModuleCat.{u} k} {W : ProfiniteVect k}
    (e : (discrete k).obj V ≅ (pro k).obj W) : Module.Finite k V := by
  let a : V ≅ (dual k).obj W := (first k).mapIso e
  let b : ModuleCat.of k (Module.Dual k (Module.Dual k V)) ≅ (dual k).obj W :=
    ((second k) ⋙ dual k).mapIso e
  have h : (a ≪≫ b.symm).hom = ModuleCat.ofHom (Module.Dual.eval k V) := by
    change a.hom ≫ b.inv = _
    apply (Iso.comp_inv_eq b).2
    have hw := e.hom.w
    change a.hom ≫ 𝟙 _ = ModuleCat.ofHom (Module.Dual.eval k V) ≫ b.hom at hw
    rw [Category.comp_id] at hw
    exact hw
  letI : Module.IsReflexive k V := ⟨by
    change Function.Bijective (ModuleCat.ofHom (Module.Dual.eval k V)).hom
    rw [← h]
    exact (a ≪≫ b.symm).toLinearEquiv.bijective⟩
  exact Module.instFiniteDimensionalOfIsReflexive k V

private theorem intersection (X : D k) :
    ((discrete k).essImage X ∧ (pro k).essImage X) ↔
      ((ModuleCat.isFG.{u} k).ι ⋙ discrete k).essImage X := by
  constructor
  · rintro ⟨⟨V, ⟨e⟩⟩, ⟨W, ⟨f⟩⟩⟩
    exact ⟨⟨V, finite_of_iso k (e ≪≫ f.symm)⟩, ⟨e⟩⟩
  · rintro ⟨V, ⟨e⟩⟩
    exact ⟨⟨V.obj, ⟨e⟩⟩, ⟨(finiteToProfinite k).obj V, ⟨(agree k).symm.app V ≪≫ e⟩⟩⟩

end

end OMA.Pairing

open OMA.Pairing in
theorem OMA.solution : type_of% @OMA.S_mo_486689.main := by
  intro k hk
  exact ⟨D k, inferInstance, pairingAbelian k, ⟨selfDual k⟩,
    discrete k, pro k, ⟨discreteFF k⟩, ⟨proFF k⟩, ⟨agree k⟩, intersection k⟩
