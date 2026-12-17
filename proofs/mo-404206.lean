import OMAStatements.S_mo_404206

open CategoryTheory Opposite
open OMA.S_mo_404206

namespace OMA.P_mo_404206

universe u v w m

variable {C : Type v} [Category.{w} C]
variable {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ RingCat.{u}}

def diagonal : C ⥤ Arrow C where
  obj x := Arrow.mk (𝟙 x)
  map f := Arrow.homMk' f f (by simp)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

def diagonalToArrow : (Arrow.leftFunc ⋙ diagonal : Arrow C ⥤ Arrow C) ⟶ 𝟭 _ where
  app a := Arrow.homMk (𝟙 _) a.hom (by
    change 𝟙 a.left ≫ a.hom = 𝟙 a.left ≫ a.hom
    rfl)
  naturality a b f := by
    apply Arrow.hom_ext
    · change f.left ≫ 𝟙 b.left = 𝟙 a.left ≫ f.left
      simp
    · change f.left ≫ b.hom = a.hom ≫ f.right
      exact f.w

/-- The slice presentation used for the module at an object of the stack. -/
lemma sliceProjectionIsEquivalence {D : Type*} [Category D]
    (p : C ⥤ D) [p.IsFibered]
    (hcart : ∀ ⦃a b : C⦄ (f : a ⟶ b), p.IsStronglyCartesian (p.map f) f)
    (x : C) : (Over.post (X := x) p).IsEquivalence := by
  let F : Over x ⥤ Over (p.obj x) := Over.post p
  have hfull : F.Full := ⟨by
      intro a b f
      let g : p.obj a.left ⟶ p.obj b.left := f.left
      have hw : p.map a.hom = g ≫ p.map b.hom := (Over.w f).symm
      letI : p.IsHomLift (g ≫ p.map b.hom) a.hom := hw ▸ IsHomLift.map p a.hom
      obtain ⟨lift, ⟨hLift, hfac⟩, _⟩ := (hcart b.hom).universal_property' g a.hom
      refine ⟨Over.homMk lift hfac, Over.OverMorphism.ext ?_⟩
      exact (@IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ g lift hLift).symm⟩
  have hfaithful : F.Faithful := ⟨by
      intro a b f g h
      have hl : p.map f.left = p.map g.left := congrArg Over.Hom.left h
      letI := hcart b.hom
      letI : p.IsHomLift (p.map f.left) g.left := hl.symm ▸ inferInstance
      apply Over.OverMorphism.ext
      exact Functor.IsStronglyCartesian.ext p (p.map b.hom) b.hom (p.map f.left)
        ((Over.w f).trans (Over.w g).symm)⟩
  have hsurj : F.EssSurj := ⟨by
      intro y
      obtain ⟨b, f, hf⟩ := Functor.IsPreFibered.exists_isCartesian' (p := p) y.hom
      letI := hf
      have hb := IsHomLift.domain_eq p y.hom f
      refine ⟨Over.mk f, ⟨Over.isoMk (eqToIso hb) ?_⟩⟩
      change eqToHom hb ≫ y.hom = p.map f
      simpa using (IsHomLift.fac' p y.hom f).symm⟩
  exact ⟨hfaithful, hfull, hsurj⟩

lemma sheafOfSlices {A : Type*} [Category A] (P : Cᵒᵖ ⥤ A)
    (h : ∀ x, Presheaf.IsSheaf (J.over x) ((Over.forget x).op ⋙ P)) :
    Presheaf.IsSheaf J P := by
  intro E x S hS z hz
  let q : Over x := Over.mk (𝟙 x)
  let U : Sieve q := (Sieve.overEquiv q).symm S
  have hU : U ∈ (J.over x) q := J.overEquiv_symm_mem_over q S hS
  let z' := z.functorPullback (Over.forget x) (Z := q)
  obtain ⟨t, ht, hu⟩ := h x E U hU z' (hz.functorPullback _)
  refine ⟨t, ?_, ?_⟩
  · intro Y f hf
    let ff : Over.mk f ⟶ q := Over.homMk f (by simp [q])
    exact ht ff hf
  · intro t' ht'
    exact hu t' (fun Y f hf => ht' f.left hf)

noncomputable def pullLeft :
    PresheafOfModules.{m} R ⥤ PresheafOfModules.{m} (Arrow.leftFunc.op ⋙ R) :=
  PresheafOfModules.pushforward₀ Arrow.leftFunc R

noncomputable def evalIdentity :
    PresheafOfModules.{m} (Arrow.leftFunc.op ⋙ R) ⥤ PresheafOfModules.{m} R :=
  PresheafOfModules.pushforward₀ diagonal (Arrow.leftFunc.op ⋙ R)

noncomputable def fromModules : Modules.{u, v, w, m} J R ⥤ CartesianFamilies.{u, v, w, m} J R where
  obj M := ⟨pullLeft.obj M.obj, by
    constructor
    · intro x
      exact (Over.forget x).op_comp_isSheaf_of_isSheaf _ J _ M.property
    · intro a b f hf
      change IsIso (M.obj.presheaf.map f.left.op)
      infer_instance⟩
  map f := ObjectProperty.homMk (pullLeft.map f.hom)
  map_id _ := by apply ObjectProperty.hom_ext; rfl
  map_comp f g := by apply ObjectProperty.hom_ext; rfl

noncomputable def transition
    (M : CartesianFamilies.{u, v, w, m} J R) (a : (Arrow C)ᵒᵖ) :
    M.obj.obj a ⟶ (pullLeft.obj (evalIdentity.obj M.obj)).obj a :=
  M.obj.map (diagonalToArrow.app a.unop).op ≫
    (ModuleCat.restrictScalarsId' _ (by
      change (R.map (𝟙 (Arrow.leftFunc.op.obj a))).hom = _
      exact congrArg RingCat.Hom.hom (R.map_id _))).hom.app _

noncomputable def transitionIso
    (M : CartesianFamilies.{u, v, w, m} J R) :
    M.obj ≅ pullLeft.obj (evalIdentity.obj M.obj) := by
  refine PresheafOfModules.isoMk (fun a => ?_) ?_
  · have hi : IsIso (M.obj.presheaf.map (diagonalToArrow.app a.unop).op) :=
      M.property.2 _ (by change IsIso (𝟙 a.unop.left); infer_instance)
    letI : IsIso (transition M a) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        ((ConcreteCategory.isIso_iff_bijective
          (M.obj.presheaf.map (diagonalToArrow.app a.unop).op)).mp hi)
    exact asIso (transition M a)
  · intro a b f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change M.obj.map (diagonalToArrow.app b.unop).op (M.obj.map f x) =
      M.obj.map ((Arrow.leftFunc ⋙ diagonal).op.map f)
        (M.obj.map (diagonalToArrow.app a.unop).op x)
    rw [← M.obj.map_comp_apply, ← M.obj.map_comp_apply]
    apply M.obj.congr_map_apply
    exact congrArg Quiver.Hom.op (diagonalToArrow.naturality f.unop).symm

noncomputable def toModules : CartesianFamilies.{u, v, w, m} J R ⥤ Modules.{u, v, w, m} J R where
  obj M := ⟨evalIdentity.obj M.obj, by
    apply sheafOfSlices
    intro x
    let e := Functor.isoWhiskerLeft (slice x).op
      ((PresheafOfModules.toPresheaf _).mapIso (transitionIso M))
    exact (Presheaf.isSheaf_of_iso_iff e).mp (M.property.1 x)⟩
  map f := ObjectProperty.homMk (evalIdentity.map f.hom)
  map_id _ := by apply ObjectProperty.hom_ext; rfl
  map_comp f g := by apply ObjectProperty.hom_ext; rfl

noncomputable def unitIso :
    𝟭 (Modules.{u, v, w, m} J R) ≅ fromModules ⋙ toModules :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (Iso.refl M.obj)) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro x
    change f.hom.app x ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.app x
    simp)

noncomputable def inverseCounit :
    𝟭 (CartesianFamilies.{u, v, w, m} J R) ≅ toModules ⋙ fromModules :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (transitionIso M)) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    exact (PresheafOfModules.naturality_apply f.hom
      (diagonalToArrow.app a.unop).op t).symm)

noncomputable def equivalence :
    Modules.{u, v, w, m} J R ≌ CartesianFamilies.{u, v, w, m} J R :=
  CategoryTheory.Equivalence.mk fromModules toModules unitIso inverseCounit.symm

end OMA.P_mo_404206

theorem OMA.solution : type_of% @OMA.S_mo_404206.main := by
  intros
  exact ⟨OMA.P_mo_404206.equivalence⟩
