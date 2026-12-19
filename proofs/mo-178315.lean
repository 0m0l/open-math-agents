import OMAStatements.S_mo_178315
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory


open CategoryTheory Limits HomotopicalAlgebra

namespace OMA.ReflectiveWFS

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- The morphisms inverted by the reflector. -/
abbrev invertedBy (L : C ⥤ D) : MorphismProperty C :=
  (MorphismProperty.isomorphisms D).inverseImage L

private theorem isIso_map_unit {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)
    [U.Full] [U.Faithful] (X : C) : IsIso (L.map (adj.unit.app X)) := by
  have e : L.map (adj.unit.app X) ≫ adj.counit.app (L.obj X) = 𝟙 (L.obj X) :=
    adj.left_triangle_components X
  have h : IsIso (L.map (adj.unit.app X) ≫ adj.counit.app (L.obj X)) :=
    e.symm ▸ (inferInstance : IsIso (𝟙 (L.obj X)))
  exact IsIso.of_isIso_comp_right (L.map (adj.unit.app X)) (adj.counit.app (L.obj X))

private theorem map_rightAdjoint_mem_rlp {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)
    {X Y : D} (f : X ⟶ Y) : (invertedBy L).rlp (U.map f) := by
  intro A B i hi
  have : IsIso (L.map i) := hi
  exact (adj.hasLiftingProperty_iff i f).mp inferInstance

/-- The ordinary reflective weak factorization system for a pullback-preserving reflector. -/
theorem reflective_wfs {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)
    [U.Full] [U.Faithful] [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan L] :
    MorphismProperty.IsWeakFactorizationSystem (invertedBy L) (invertedBy L).rlp := by
  have : MorphismProperty.HasFactorization (invertedBy L) (invertedBy L).rlp := by
    constructor
    intro X Y f
    let a := U.map (L.map f)
    let b := adj.unit.app Y
    have hnat : adj.unit.app X ≫ a = f ≫ b := (adj.unit.naturality f).symm
    let i : X ⟶ pullback a b := pullback.lift (adj.unit.app X) f hnat
    let p := pullback.snd a b
    refine ⟨{ Z := pullback a b, i := i, p := p, fac := ?_, hi := ?_, hp := ?_ }⟩
    · exact pullback.lift_snd _ _ hnat
    · change IsIso (L.map i)
      have : IsIso (L.map b) := isIso_map_unit adj Y
      have : IsIso (L.map (pullback.fst a b)) :=
        ((IsPullback.of_hasPullback a b).map L).isIso_fst_of_isIso
      have hi_fst : i ≫ pullback.fst a b = adj.unit.app X := pullback.lift_fst _ _ hnat
      have : IsIso (L.map i ≫ L.map (pullback.fst a b)) := by
        rw [← L.map_comp, hi_fst]
        exact isIso_map_unit adj X
      exact IsIso.of_isIso_comp_right (L.map i) (L.map (pullback.fst a b))
    · exact MorphismProperty.pullback_snd a b (map_rightAdjoint_mem_rlp adj (L.map f))
  exact MorphismProperty.IsWeakFactorizationSystem.mk' (invertedBy L) (invertedBy L).rlp
    (fun i p hi hp => hp i hi)

private theorem isIso_map_counit {L : C ⥤ D} {U : D ⥤ C} (adj : U ⊣ L)
    [U.Full] [U.Faithful] (X : C) : IsIso (L.map (adj.counit.app X)) := by
  have e : adj.unit.app (L.obj X) ≫ L.map (adj.counit.app X) = 𝟙 (L.obj X) :=
    adj.right_triangle_components X
  have h : IsIso (adj.unit.app (L.obj X) ≫ L.map (adj.counit.app X)) :=
    e.symm ▸ (inferInstance : IsIso (𝟙 (L.obj X)))
  exact IsIso.of_isIso_comp_left (adj.unit.app (L.obj X)) (L.map (adj.counit.app X))

private theorem map_leftAdjoint_mem_llp {L : C ⥤ D} {U : D ⥤ C} (adj : U ⊣ L)
    {X Y : D} (f : X ⟶ Y) : (invertedBy L).llp (U.map f) := by
  intro A B p hp
  have : IsIso (L.map p) := hp
  exact (adj.hasLiftingProperty_iff f p).mpr inferInstance

/-- The dual system for a pushout-preserving coreflector. -/
theorem coreflective_wfs {L : C ⥤ D} {U : D ⥤ C} (adj : U ⊣ L)
    [U.Full] [U.Faithful] [HasPushouts C] [PreservesColimitsOfShape WalkingSpan L] :
    MorphismProperty.IsWeakFactorizationSystem (invertedBy L).llp (invertedBy L) := by
  have : MorphismProperty.HasFactorization (invertedBy L).llp (invertedBy L) := by
    constructor
    intro X Y f
    let a := adj.counit.app X
    let b := U.map (L.map f)
    have hnat : a ≫ f = b ≫ adj.counit.app Y := (adj.counit.naturality f).symm
    let i := pushout.inl a b
    let p : pushout a b ⟶ Y := pushout.desc f (adj.counit.app Y) hnat
    refine ⟨{ Z := pushout a b, i := i, p := p, fac := ?_, hi := ?_, hp := ?_ }⟩
    · exact pushout.inl_desc _ _ hnat
    · exact MorphismProperty.pushout_inl a b (map_leftAdjoint_mem_llp adj (L.map f))
    · change IsIso (L.map p)
      have : IsIso (L.map a) := isIso_map_counit adj X
      have : IsIso (L.map (pushout.inr a b)) :=
        ((IsPushout.of_hasPushout a b).map L).isIso_inr_of_isIso
      have hp_inr : pushout.inr a b ≫ p = adj.counit.app Y := pushout.inr_desc _ _ hnat
      have : IsIso (L.map (pushout.inr a b) ≫ L.map p) := by
        rw [← L.map_comp, hp_inr]
        exact isIso_map_counit adj Y
      exact IsIso.of_isIso_comp_left (L.map (pushout.inr a b)) (L.map p)
  exact MorphismProperty.IsWeakFactorizationSystem.mk' (invertedBy L).llp (invertedBy L)
    (fun i p hi hp => hi p hp)

private theorem isIso_of_self_lifting {X Y : C} (f : X ⟶ Y)
    [HasLiftingProperty f f] : IsIso f := by
  let sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- The model structure of a pullback-preserving reflector. Its cofibrations are all morphisms. -/
noncomputable abbrev reflectiveModel {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)
    [U.Full] [U.Faithful] [HasFiniteLimits C] [HasFiniteColimits C]
    [PreservesLimitsOfShape WalkingCospan L] : ModelCategory C := by
  letI : CategoryWithWeakEquivalences C := ⟨invertedBy L⟩
  letI : CategoryWithFibrations C := ⟨(invertedBy L).rlp⟩
  letI : CategoryWithCofibrations C := ⟨⊤⟩
  have := reflective_wfs adj
  refine
    { categoryWithWeakEquivalences := ⟨invertedBy L⟩
      categoryWithFibrations := ⟨(invertedBy L).rlp⟩
      categoryWithCofibrations := ⟨⊤⟩
      cm2 := (inferInstance : (invertedBy L).HasTwoOutOfThreeProperty)
      cm3a := (inferInstance : (invertedBy L).IsStableUnderRetracts)
      cm3b := (inferInstance : (invertedBy L).rlp.IsStableUnderRetracts)
      cm3c := ⟨fun _ _ => trivial⟩
      cm4a := ?_
      cm4b := ?_
      cm5a := ?_
      cm5b := ?_ }
  · intro A B X Y i p hi hw hp
    exact (show (invertedBy L).rlp p from hp.mem) i hw.mem
  · intro A B X Y i p hi hp hw
    have : HasLiftingProperty p p := (show (invertedBy L).rlp p from hp.mem) p hw.mem
    have : IsIso p := isIso_of_self_lifting p
    infer_instance
  · constructor
    intro X Y f
    let data := MorphismProperty.factorizationData (invertedBy L) (invertedBy L).rlp f
    exact ⟨{
      Z := data.Z
      i := data.i
      p := data.p
      fac := data.fac
      hi := ⟨trivial, data.hi⟩
      hp := data.hp }⟩
  · constructor
    intro X Y f
    refine ⟨{ Z := Y, i := f, p := 𝟙 Y, hi := trivial, hp := ⟨?_, ?_⟩ }⟩
    · exact MorphismProperty.rlp_of_isIso _ _
    · change IsIso (L.map (𝟙 Y))
      infer_instance

/-- The model structure of a pushout-preserving coreflector. Its fibrations are all morphisms. -/
noncomputable abbrev coreflectiveModel {L : C ⥤ D} {U : D ⥤ C} (adj : U ⊣ L)
    [U.Full] [U.Faithful] [HasFiniteLimits C] [HasFiniteColimits C]
    [PreservesColimitsOfShape WalkingSpan L] : ModelCategory C := by
  letI : CategoryWithWeakEquivalences C := ⟨invertedBy L⟩
  letI : CategoryWithFibrations C := ⟨⊤⟩
  letI : CategoryWithCofibrations C := ⟨(invertedBy L).llp⟩
  have := coreflective_wfs adj
  refine
    { categoryWithWeakEquivalences := ⟨invertedBy L⟩
      categoryWithFibrations := ⟨⊤⟩
      categoryWithCofibrations := ⟨(invertedBy L).llp⟩
      cm2 := (inferInstance : (invertedBy L).HasTwoOutOfThreeProperty)
      cm3a := (inferInstance : (invertedBy L).IsStableUnderRetracts)
      cm3b := ⟨fun _ _ => trivial⟩
      cm3c := (inferInstance : (invertedBy L).llp.IsStableUnderRetracts)
      cm4a := ?_
      cm4b := ?_
      cm5a := ?_
      cm5b := ?_ }
  · intro A B X Y i p hi hw hp
    have : HasLiftingProperty i i := (show (invertedBy L).llp i from hi.mem) i hw.mem
    have : IsIso i := isIso_of_self_lifting i
    infer_instance
  · intro A B X Y i p hi hp hw
    exact (show (invertedBy L).llp i from hi.mem) p hw.mem
  · constructor
    intro X Y f
    refine ⟨{ Z := X, i := 𝟙 X, p := f, hi := ⟨?_, ?_⟩, hp := trivial }⟩
    · exact MorphismProperty.llp_of_isIso _ _
    · change IsIso (L.map (𝟙 X))
      infer_instance
  · constructor
    intro X Y f
    let data := MorphismProperty.factorizationData (invertedBy L).llp (invertedBy L) f
    exact ⟨{
      Z := data.Z
      i := data.i
      p := data.p
      fac := data.fac
      hi := data.hi
      hp := ⟨trivial, data.hp⟩ }⟩

/-- Every morphism is a cofibration in the reflective model structure. -/
theorem reflectiveModel_cofibration {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)
    [U.Full] [U.Faithful] [HasFiniteLimits C] [HasFiniteColimits C]
    [PreservesLimitsOfShape WalkingCospan L] {X Y : C} (f : X ⟶ Y) :
    letI : ModelCategory C := reflectiveModel adj
    Cofibration f := by
  let : ModelCategory C := reflectiveModel adj
  exact ⟨trivial⟩

/-- The left adjoint takes each object into the cofibrant objects of the coreflective model. -/
theorem coreflectiveModel_isCofibrant {L : C ⥤ D} {U : D ⥤ C} (adj : U ⊣ L)
    [U.Full] [U.Faithful] [HasFiniteLimits C] [HasFiniteColimits C] [HasInitial D]
    [PreservesColimitsOfShape WalkingSpan L] (X : D) :
    letI : ModelCategory C := coreflectiveModel adj
    IsCofibrant (U.obj X) := by
  let : ModelCategory C := coreflectiveModel adj
  let : PreservesColimitsOfSize.{0, 0} U := adj.leftAdjoint_preservesColimits
  have h := isColimitOfHasInitialOfPreservesColimit U
  exact (isCofibrant_iff_of_isInitial (U.map (initial.to X)) h).mpr
    ⟨map_leftAdjoint_mem_llp adj (initial.to X)⟩

/-- The coreflection counit is an objectwise weak equivalence. -/
theorem coreflectiveModel_weakEquivalence_counit {L : C ⥤ D} {U : D ⥤ C} (adj : U ⊣ L)
    [U.Full] [U.Faithful] [HasFiniteLimits C] [HasFiniteColimits C]
    [PreservesColimitsOfShape WalkingSpan L] (X : C) :
    letI : ModelCategory C := coreflectiveModel adj
    WeakEquivalence (adj.counit.app X) := by
  let : ModelCategory C := coreflectiveModel adj
  exact ⟨isIso_map_counit adj X⟩

/-- The trivial cofibrations in the coreflective model structure are the isomorphisms. -/
theorem coreflectiveModel_trivialCofibrations {L : C ⥤ D} {U : D ⥤ C} (adj : U ⊣ L)
    [U.Full] [U.Faithful] [HasFiniteLimits C] [HasFiniteColimits C]
    [PreservesColimitsOfShape WalkingSpan L] :
    letI : ModelCategory C := coreflectiveModel adj
    trivialCofibrations C = MorphismProperty.isomorphisms C := by
  let : ModelCategory C := coreflectiveModel adj
  ext X Y f
  change ((invertedBy L).llp f ∧ invertedBy L f) ↔ IsIso f
  constructor
  · rintro ⟨hc, hw⟩
    have : HasLiftingProperty f f := hc f hw
    exact isIso_of_self_lifting f
  · intro hi
    exact ⟨MorphismProperty.llp_of_isIso _ _, inferInstanceAs (IsIso (L.map f))⟩

end OMA.ReflectiveWFS

/-! The collage of a functor, used in the private construction for MO 178315. -/

universe v u w u' w' t

namespace CategoryTheory

inductive LocalizationCollage {A : Type u} {H : Type w}
    [Category.{v} A] [Category.{v} H] (γ : A ⥤ H) where
  | lower (h : H)
  | upper (a : A)

namespace LocalizationCollage

open CategoryTheory.Functor

variable {A : Type u} {H : Type w} [Category.{v} A] [Category.{v} H] (γ : A ⥤ H)

abbrev hom : LocalizationCollage γ → LocalizationCollage γ → Type v
  | .lower h, .lower k => h ⟶ k
  | .upper a, .upper b => a ⟶ b
  | .lower h, .upper a => h ⟶ γ.obj a
  | .upper _, .lower _ => PEmpty

def id : (X : LocalizationCollage γ) → hom γ X X
  | .lower h => 𝟙 h
  | .upper a => 𝟙 a

def comp : {X Y Z : LocalizationCollage γ} → hom γ X Y → hom γ Y Z → hom γ X Z
  | .lower _, .lower _, .lower _, f, g => f ≫ g
  | .lower _, .lower _, .upper _, f, g => f ≫ g
  | .lower _, .upper _, .upper _, f, g => f ≫ γ.map g
  | .upper _, .upper _, .upper _, f, g => f ≫ g
  | .upper _, .lower _, _, f, _ => f.elim
  | _, .upper _, .lower _, _, g => g.elim

instance : Category.{v} (LocalizationCollage γ) where
  Hom := hom γ
  id := id γ
  comp := comp γ
  id_comp := by
    rintro (X | X) (Y | Y) f
    · exact Category.id_comp f
    · exact Category.id_comp f
    · exact PEmpty.elim f
    · exact Category.id_comp f
  comp_id := by
    rintro (X | X) (Y | Y) f
    · exact Category.comp_id f
    · change f ≫ γ.map (𝟙 Y) = f
      rw [Functor.map_id, Category.comp_id]
    · exact PEmpty.elim f
    · exact Category.comp_id f
  assoc := by
    rintro (W | W) (X | X) (Y | Y) (Z | Z) f g h
    · exact Category.assoc f g h
    · exact Category.assoc f g h
    · exact PEmpty.elim h
    · exact Category.assoc f g (γ.map h)
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · change (f ≫ γ.map g) ≫ γ.map h = f ≫ γ.map (g ≫ h)
      rw [Functor.map_comp, Category.assoc]
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · exact Category.assoc f g h

def includeLower : H ⥤ LocalizationCollage γ where
  obj := lower
  map f := f

def includeUpper : A ⥤ LocalizationCollage γ where
  obj := upper
  map f := f

def includeLowerFullyFaithful : (includeLower γ).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

def includeUpperFullyFaithful : (includeUpper γ).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

def bridgeAt (a : A) : (includeLower γ).obj (γ.obj a) ⟶ (includeUpper γ).obj a :=
  𝟙 (γ.obj a)

variable {B : Type u'} {K : Type w'} [Category.{v} B] [Category.{v} K]

def extend (δ : B ⥤ K) (F : A ⥤ B) (G : H ⥤ K) (e : γ ⋙ G ⟶ F ⋙ δ) :
    LocalizationCollage γ ⥤ LocalizationCollage δ where
  obj
    | .lower h => .lower (G.obj h)
    | .upper a => .upper (F.obj a)
  map {X Y} f := by
    rcases X with (h | a) <;> rcases Y with (k | b)
    · exact G.map f
    · change G.obj h ⟶ δ.obj (F.obj b)
      exact G.map f ≫ e.app b
    · exact f.elim
    · exact F.map f
  map_id := by
    rintro (X | X)
    · exact G.map_id X
    · exact F.map_id X
  map_comp := by
    rintro (X | X) (Y | Y) (Z | Z) f g
    · exact G.map_comp f g
    · change (X ⟶ Y) at f
      change (Y ⟶ γ.obj Z) at g
      change G.map (f ≫ g) ≫ e.app _ = G.map f ≫ (G.map g ≫ e.app _)
      rw [G.map_comp, Category.assoc]
    · exact g.elim
    · change (X ⟶ γ.obj Y) at f
      change (Y ⟶ Z) at g
      change G.map (f ≫ γ.map g) ≫ e.app _ = (G.map f ≫ e.app _) ≫ δ.map (F.map g)
      have he := e.naturality g
      change G.map (γ.map g) ≫ e.app _ = e.app _ ≫ δ.map (F.map g) at he
      simp only [G.map_comp, Category.assoc, he]
    · exact f.elim
    · exact f.elim
    · exact g.elim
    · exact F.map_comp f g

theorem extend_bridgeAt (δ : B ⥤ K) (F : A ⥤ B) (G : H ⥤ K) (e : γ ⋙ G ⟶ F ⋙ δ)
    (a : A) :
    (extend γ δ F G e).map (bridgeAt γ a) =
      (show LocalizationCollage.hom δ (.lower (G.obj (γ.obj a))) (.upper (F.obj a)) from e.app a) :=
  by
    change G.map (𝟙 (γ.obj a)) ≫ e.app a = e.app a
    rw [G.map_id, Category.id_comp]

/-! The restriction functor and the old Yoneda embeddings. -/

open Limits Opposite

abbrev restriction : ((LocalizationCollage γ)ᵒᵖ ⥤ Type (max t v u w)) ⥤
    (Hᵒᵖ ⥤ Type (max t v u w)) :=
  (Functor.whiskeringLeft _ _ _).obj (includeLower γ).op

def upperYoneda : A ⥤ (LocalizationCollage γ)ᵒᵖ ⥤ Type (max t v u w) :=
  includeUpper γ ⋙ uliftYoneda.{max t v u w}

theorem restrict_upperYoneda :
    upperYoneda.{v, u, w, t} γ ⋙ restriction.{v, u, w, t} γ = γ ⋙ uliftYoneda.{max t v u w} := rfl

theorem restrict_lowerYoneda :
    includeLower γ ⋙ uliftYoneda.{max t v u w} ⋙ restriction.{v, u, w, t} γ =
      (uliftYoneda.{max t v u w} : H ⥤ _) := rfl

theorem restrict_bridgeAt (a : A) :
    (restriction.{v, u, w, t} γ).map (uliftYoneda.{max t v u w}.map (bridgeAt γ a)) =
      𝟙 (uliftYoneda.{max t v u w}.obj (γ.obj a)) := by
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨f⟩ := x
  change ULift.up (f ≫ 𝟙 (γ.obj a)) = ULift.up f
  exact congrArg ULift.up (Category.comp_id f)

instance : (includeLower γ).Full := (includeLowerFullyFaithful γ).full
instance : (includeLower γ).Faithful := (includeLowerFullyFaithful γ).faithful

instance : (includeUpper γ).Full := (includeUpperFullyFaithful γ).full
instance : (includeUpper γ).Faithful := (includeUpperFullyFaithful γ).faithful

instance : (upperYoneda.{v, u, w, t} γ).Full := by
  dsimp [upperYoneda]
  infer_instance

instance : (upperYoneda.{v, u, w, t} γ).Faithful := by
  dsimp [upperYoneda]
  infer_instance

instance (P : Hᵒᵖ ⥤ Type t) [HasColimitsOfSize.{v, max w v} (Type t)] :
    Functor.HasPointwiseLeftKanExtension (includeLower γ).op P :=
  fun _ => inferInstance

instance (P : Hᵒᵖ ⥤ Type t) [HasLimitsOfSize.{v, max w v} (Type t)] :
    Functor.HasPointwiseRightKanExtension (includeLower γ).op P :=
  fun _ => inferInstance

noncomputable abbrev restrictionLeft : (Hᵒᵖ ⥤ Type (max t v u w)) ⥤
    ((LocalizationCollage γ)ᵒᵖ ⥤ Type (max t v u w)) :=
  (includeLower γ).op.lan

noncomputable abbrev restrictionRight : (Hᵒᵖ ⥤ Type (max t v u w)) ⥤
    ((LocalizationCollage γ)ᵒᵖ ⥤ Type (max t v u w)) :=
  (includeLower γ).op.ran

noncomputable abbrev restrictionLeftAdjunction :
    restrictionLeft.{v, u, w, t} γ ⊣ restriction.{v, u, w, t} γ :=
  (includeLower γ).op.lanAdjunction (Type (max t v u w))

noncomputable abbrev restrictionRightAdjunction :
    restriction.{v, u, w, t} γ ⊣ restrictionRight.{v, u, w, t} γ :=
  (includeLower γ).op.ranAdjunction (Type (max t v u w))

noncomputable instance : (restrictionLeft.{v, u, w, t} γ).Full :=
  (restrictionLeftAdjunction.{v, u, w, t} γ).fullyFaithfulLOfIsIsoUnit.full

instance : (restrictionLeft.{v, u, w, t} γ).Faithful :=
  (restrictionLeftAdjunction.{v, u, w, t} γ).fullyFaithfulLOfIsIsoUnit.faithful

noncomputable instance : (restrictionRight.{v, u, w, t} γ).Full :=
  (restrictionRightAdjunction.{v, u, w, t} γ).fullyFaithfulROfIsIsoCounit.full

instance : (restrictionRight.{v, u, w, t} γ).Faithful :=
  (restrictionRightAdjunction.{v, u, w, t} γ).fullyFaithfulROfIsIsoCounit.faithful

instance : (restriction.{v, u, w, t} γ).IsLocalization
    ((MorphismProperty.isomorphisms _).inverseImage (restriction.{v, u, w, t} γ)) :=
  (restrictionRightAdjunction.{v, u, w, t} γ).isLocalization

theorem isLeftDerived_whiskerCounit {J K Z : Type*} [Category* J] [Category* K] [Category* Z]
    {l : K ⥤ J} {r : J ⥤ K} (adj : l ⊣ r) (T : J ⥤ Z)
    (W : MorphismProperty J) [r.IsLocalization W] :
    (l ⋙ T).IsLeftDerivedFunctor ((adj.whiskerLeft (C := Z)).counit.app T) W := by
  refine ⟨⟨⟨?_⟩⟩⟩
  exact mkTerminalOfRightAdjoint _ (adj.whiskerLeft (C := Z)) T

section PresheafExtension

variable {C D HC HD : Type u} [Category.{v} C] [Category.{v} D]
  [Category.{v} HC] [Category.{v} HD]
  (qC : C ⥤ HC) (qD : D ⥤ HD) (F : C ⥤ D) (G : HC ⥤ HD) (e : qC ⋙ G ⟶ F ⋙ qD)

abbrev Presheaves (T : Type u) [Category.{v} T] := Tᵒᵖ ⥤ Type (max v u)

instance (P : Presheaves (LocalizationCollage qC)) :
    (extend qC qD F G e).op.HasPointwiseLeftKanExtension P :=
  fun _ => inferInstance

noncomputable def presheafExtension :
    Presheaves (LocalizationCollage qC) ⥤ Presheaves (LocalizationCollage qD) :=
  (extend qC qD F G e).op.lan

noncomputable def presheafExtensionAdjunction : presheafExtension qC qD F G e ⊣
    (Functor.whiskeringLeft _ _ _).obj (extend qC qD F G e).op :=
  (extend qC qD F G e).op.lanAdjunction (Type (max v u))

noncomputable def presheafExtensionYoneda :
    (uliftYoneda.{max u v} : LocalizationCollage qC ⥤ _) ⋙ presheafExtension qC qD F G e ≅
      extend qC qD F G e ⋙ (uliftYoneda.{max u v} : LocalizationCollage qD ⥤ _) :=
  (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{u} (extend qC qD F G e)).symm

noncomputable def extendsOld :
    upperYoneda.{v, u, u, 0} qC ⋙ presheafExtension qC qD F G e ≅
      F ⋙ upperYoneda.{v, u, u, 0} qD :=
  (Functor.associator _ _ _) ≪≫ isoWhiskerLeft _ (presheafExtensionYoneda qC qD F G e)

noncomputable def extendsLower :
    ((includeLower qC ⋙ uliftYoneda.{max u v}) ⋙ presheafExtension qC qD F G e) ≅
      G ⋙ includeLower qD ⋙ uliftYoneda.{max u v} :=
  (Functor.associator _ _ _) ≪≫ isoWhiskerLeft _ (presheafExtensionYoneda qC qD F G e)

noncomputable def restrictionLeftYoneda :
    (uliftYoneda.{max u v} : HC ⥤ _) ⋙ restrictionLeft.{v, u, u, 0} qC ≅
      includeLower qC ⋙ uliftYoneda.{max u v} :=
  (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{u} (includeLower qC)).symm

end PresheafExtension

end LocalizationCollage

end CategoryTheory
namespace CategoryTheory.LocalizationCollage

open Limits CategoryTheory.Functor OMA.ReflectiveWFS HomotopicalAlgebra

variable {C D HC HD : Type u} [Category.{v} C] [Category.{v} D]
  [Category.{v} HC] [Category.{v} HD]
  (qC : C ⥤ HC) (qD : D ⥤ HD) (F : C ⥤ D) (G : HC ⥤ HD) (e : qC ⋙ G ⟶ F ⋙ qD)

noncomputable abbrev sourceCompletion : ModelCategory (Presheaves (LocalizationCollage qC)) :=
  coreflectiveModel (restrictionLeftAdjunction.{v, u, u, 0} qC)

noncomputable abbrev targetCompletion : ModelCategory (Presheaves (LocalizationCollage qD)) :=
  reflectiveModel (restrictionRightAdjunction.{v, u, u, 0} qD)

theorem sourceFibration {X Y : Presheaves (LocalizationCollage qC)} (f : X ⟶ Y) :
    letI : ModelCategory (Presheaves (LocalizationCollage qC)) := sourceCompletion qC
    Fibration f := by
  let : ModelCategory (Presheaves (LocalizationCollage qC)) := sourceCompletion qC
  exact ⟨trivial⟩

theorem extensionQuillen {X Y : Presheaves (LocalizationCollage qC)} (f : X ⟶ Y) :
    letI : ModelCategory (Presheaves (LocalizationCollage qC)) := sourceCompletion qC
    letI : ModelCategory (Presheaves (LocalizationCollage qD)) := targetCompletion qD
    Cofibration ((presheafExtension qC qD F G e).map f) ∧
    (trivialCofibrations _ f → trivialCofibrations _ ((presheafExtension qC qD F G e).map f)) := by
  have hc := reflectiveModel_cofibration (restrictionRightAdjunction.{v, u, u, 0} qD)
    ((presheafExtension qC qD F G e).map f)
  refine ⟨hc, fun h => ⟨hc.mem, ?_⟩⟩
  have hf : IsIso f := by
    have eq := coreflectiveModel_trivialCofibrations (restrictionLeftAdjunction.{v, u, u, 0} qC)
    exact Eq.mp (congrArg (fun p => p f) eq) h
  change IsIso ((restriction.{v, u, u, 0} qD).map ((presheafExtension qC qD F G e).map f))
  infer_instance

theorem cofibrantReplacement (P : Presheaves (LocalizationCollage qC)) :
    letI : ModelCategory (Presheaves (LocalizationCollage qC)) := sourceCompletion qC
    IsCofibrant ((restrictionLeft.{v, u, u, 0} qC).obj ((restriction.{v, u, u, 0} qC).obj P)) ∧
    WeakEquivalence ((restrictionLeftAdjunction.{v, u, u, 0} qC).counit.app P) :=
  ⟨coreflectiveModel_isCofibrant (restrictionLeftAdjunction.{v, u, u, 0} qC)
      ((restriction.{v, u, u, 0} qC).obj P),
    coreflectiveModel_weakEquivalence_counit (restrictionLeftAdjunction.{v, u, u, 0} qC) P⟩

theorem oldBridgeCofibrant (X : C) :
    letI : ModelCategory (Presheaves (LocalizationCollage qC)) := sourceCompletion qC
    IsCofibrant (uliftYoneda.{max u v}.obj ((includeLower qC).obj (qC.obj X))) ∧
      WeakEquivalence (uliftYoneda.{max u v}.map (bridgeAt qC X)) := by
  let : ModelCategory (Presheaves (LocalizationCollage qC)) := sourceCompletion qC
  let j := (restrictionLeftYoneda qC).app (qC.obj X)
  have hY : IsCofibrant ((restrictionLeft.{v, u, u, 0} qC).obj
      (uliftYoneda.{max u v}.obj (qC.obj X))) :=
    coreflectiveModel_isCofibrant (restrictionLeftAdjunction.{v, u, u, 0} qC) _
  constructor
  · exact isCofibrant_of_cofibration (hX := hY) j.hom
  · constructor
    change IsIso ((restriction.{v, u, u, 0} qC).map (uliftYoneda.{max u v}.map (bridgeAt qC X)))
    rw [restrict_bridgeAt.{v, u, u, 0}]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩

noncomputable def oldBridgeComparison (X : C) :
    uliftYoneda.{max u v}.obj (G.obj (qC.obj X)) ≅
      (restriction.{v, u, u, 0} qD).obj
        ((presheafExtension qC qD F G e).obj (uliftYoneda.{max u v}.obj
          ((includeLower qC).obj (qC.obj X)))) :=
  ((restriction.{v, u, u, 0} qD).mapIso
    ((presheafExtensionYoneda qC qD F G e).app ((includeLower qC).obj (qC.obj X)))).symm

theorem oldBridgeComparison_eq (X : C) :
    (oldBridgeComparison qC qD F G e X).hom ≫
        (restriction.{v, u, u, 0} qD).map ((presheafExtension qC qD F G e).map
          (uliftYoneda.{max u v}.map (bridgeAt qC X))) ≫
        (restriction.{v, u, u, 0} qD).map ((extendsOld qC qD F G e).hom.app X) =
      uliftYoneda.{max u v}.map (e.app X) := by
  let E := presheafExtension qC qD F G e
  let ρ := restriction.{v, u, u, 0} qD
  let α := presheafExtensionYoneda qC qD F G e
  let b := bridgeAt qC X
  have h := α.hom.naturality b
  change E.map (uliftYoneda.{max u v}.map b) ≫ α.hom.app _ =
    α.hom.app _ ≫ uliftYoneda.{max u v}.map ((extend qC qD F G e).map b) at h
  change ρ.map (α.inv.app _) ≫ ρ.map (E.map (uliftYoneda.{max u v}.map b)) ≫ ρ.map (α.hom.app _) = _
  rw [← ρ.map_comp, h, ρ.map_comp, ← Category.assoc, ← ρ.map_comp]
  simp only [Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  dsimp only [b]
  rw [extend_bridgeAt]
  rfl

noncomputable def derivedExtension : Presheaves HC ⥤ Presheaves HD :=
  restrictionLeft.{v, u, u, 0} qC ⋙ presheafExtension qC qD F G e ⋙ restriction.{v, u, u, 0} qD

noncomputable def derivedExtensionComparison : (restriction.{v, u, u, 0} qC) ⋙
    derivedExtension qC qD F G e ⟶ presheafExtension qC qD F G e ⋙ restriction.{v, u, u, 0} qD :=
  ((restrictionLeftAdjunction.{v, u, u, 0} qC).whiskerLeft (C := Presheaves HD)).counit.app _

theorem derivedExtension_isLeftDerived : (derivedExtension qC qD F G e).IsLeftDerivedFunctor
    (derivedExtensionComparison qC qD F G e) (invertedBy (restriction.{v, u, u, 0} qC)) :=
  isLeftDerived_whiskerCounit _ _ _

noncomputable def derivedExtensionOnOld :
    (uliftYoneda.{max u v} : HC ⥤ Presheaves HC) ⋙ derivedExtension qC qD F G e ≅
      G ⋙ (uliftYoneda.{max u v} : HD ⥤ Presheaves HD) :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (restrictionLeftYoneda qC) _ ≪≫
      (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (extendsLower qC qD F G e) _ ≪≫
          Functor.associator _ _ _ ≪≫
            isoWhiskerLeft G (eqToIso (restrict_lowerYoneda.{v, u, u, 0} qD))

end CategoryTheory.LocalizationCollage
open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra in
open CategoryTheory.LocalizationCollage in
theorem OMA.solution : type_of% @OMA.S_mo_178315.main := by
  intro C D HC HD _ _ _ _ _ _ qC qD _ _ F G e _
  refine ⟨{
    Source := Presheaves (LocalizationCollage qC)
    Target := Presheaves (LocalizationCollage qD)
    sourceModel := sourceCompletion qC
    targetModel := targetCompletion qD
    sourceEmbedding := upperYoneda qC
    targetEmbedding := upperYoneda qD
    sourceFullyFaithful := FullyFaithful.ofFullyFaithful _
    targetFullyFaithful := FullyFaithful.ofFullyFaithful _
    sourcePreservesWeakEquivalences := ?_
    targetPreservesWeakEquivalences := ?_
    localizeSource := restriction qC
    localizeTarget := restriction qD
    sourceLocalization := (restrictionRightAdjunction qC).isLocalization
    targetLocalization := (restrictionRightAdjunction qD).isLocalization
    sourceSquare := Iso.refl _
    targetSquare := Iso.refl _
    extension := presheafExtension qC qD F G e
    rightAdjoint := (Functor.whiskeringLeft _ _ _).obj (extend qC qD F G e).op
    extensionAdjunction := presheafExtensionAdjunction qC qD F G e
    extendsOld := extendsOld qC qD F G e
    preservesCofibrations := fun _ _ f _ => (extensionQuillen qC qD F G e f).1
    preservesTrivialCofibrations := fun _ _ f => (extensionQuillen qC qD F G e f).2
    derived := derivedExtension qC qD F G e
    comparison := derivedExtensionComparison qC qD F G e
    isLeftDerived := derivedExtension_isLeftDerived qC qD F G e
    derivedSquare := derivedExtensionOnOld qC qD F G e
    computes := ?_
    computesOld := ?_ }⟩
  · intro X Y f hf
    let : ModelCategory (Presheaves (LocalizationCollage qC)) := sourceCompletion qC
    have : IsIso (qC.map f) := Localization.inverts qC (weakEquivalences C) f hf.mem
    refine ⟨?_⟩
    change IsIso (uliftYoneda.map (qC.map f))
    infer_instance
  · intro X Y f hf
    let : ModelCategory (Presheaves (LocalizationCollage qD)) := targetCompletion qD
    have : IsIso (qD.map f) := Localization.inverts qD (weakEquivalences D) f hf.mem
    refine ⟨?_⟩
    change IsIso (uliftYoneda.map (qD.map f))
    infer_instance
  · intro P
    obtain ⟨hcof, hweq⟩ := cofibrantReplacement qC P
    refine ⟨_, (restrictionLeftAdjunction qC).counit.app P, hcof, sourceFibration qC _, hweq,
      Iso.refl _, ?_⟩
    simp [derivedExtensionComparison]
    exact Category.id_comp _
  · intro X
    obtain ⟨hc, hw⟩ := oldBridgeCofibrant qC X
    refine ⟨_, uliftYoneda.map (bridgeAt qC X), hc, sourceFibration qC _, hw,
      oldBridgeComparison qC qD F G e X, ?_⟩
    simp only [Iso.refl_hom, NatTrans.id_app]
    refine Eq.trans ?_ (oldBridgeComparison_eq qC qD F G e X)
    exact congrArg (fun z => _ ≫ _ ≫ z) (Category.comp_id _)
