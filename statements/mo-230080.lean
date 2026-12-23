import Mathlib

/-!
# Fibers of the projection after henselization along a closed subscheme

Source: https://mathoverflow.net/questions/230080

Let `Z ↪ Y` be a closed subscheme and `X = Y × 𝔸¹`.
Set `Z₁ = Z ×_Y X`. What are the scheme-theoretic fibers of the induced map
from the henselization of `X` along `Z₁` to that of `Y` along `Z`?

We describe each fiber at a point `y` by an explicit inverse limit. Index it by
étale neighborhoods `U` of `Z₁` in `X`, étale neighborhoods `V` of `Z`
in `Y`, and neighborhood maps `U → V ×_Y X`. The stage at this triple
is `U ×_V Spec κ(y)`, using the projection of the
henselization to `V` to map the residue field point to `V`. The canonical
scheme-theoretic fiber is a limit of this diagram. Henselizations in this
statement are taken as scheme limits of étale neighborhoods, whenever given.
-/

namespace OMA.S_mo_230080

open AlgebraicGeometry CategoryTheory Limits

universe u

noncomputable section

variable {Z Y X : Scheme.{u}}

/-- An étale neighborhood with its inverse image of the closed subscheme identified. -/
structure Neighborhood (i : Z ⟶ Y) where
  obj : Scheme.{u}
  map : obj ⟶ Y
  sectionMap : Z ⟶ obj
  etale : Etale map
  square : IsPullback sectionMap (𝟙 Z) map i

namespace Neighborhood

variable {i : Z ⟶ Y}

/-- A map of neighborhoods respects the maps to the base and the identified subscheme. -/
structure Hom (A B : Neighborhood i) where
  hom : A.obj ⟶ B.obj
  commBase : hom ≫ B.map = A.map
  commCenter : A.sectionMap ≫ hom = B.sectionMap

def Hom.ext {A B : Neighborhood i} {f g : Hom A B} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category (Neighborhood i) where
  Hom := Hom
  id A := ⟨𝟙 A.obj, Category.id_comp _, Category.comp_id _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.commBase, f.commBase],
    by rw [← Category.assoc, f.commCenter, g.commCenter]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

@[simp] def id_hom (V : Neighborhood i) : (𝟙 V : V ⟶ V).hom = 𝟙 V.obj := rfl

@[simp] def comp_hom {U V W : Neighborhood i} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

abbrev forget (i : Z ⟶ Y) : Neighborhood i ⥤ Scheme.{u} where
  obj A := A.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def trivial (i : Z ⟶ Y) : Neighborhood i where
  obj := Y
  map := 𝟙 Y
  sectionMap := i
  etale := inferInstance
  square := IsPullback.id_vert i

def toTrivial (A : Neighborhood i) : A ⟶ trivial i :=
  ⟨A.map, Category.comp_id _, A.square.w.trans (Category.id_comp _)⟩

end Neighborhood

abbrev inverseImage {Z Y X : Scheme.{u}} (i : Z ⟶ Y) (p : X ⟶ Y) :
    pullback i p ⟶ X := pullback.snd i p

abbrev baseChangedNeighborhood {i : Z ⟶ Y} (p : X ⟶ Y) (V : Neighborhood i) :
    Neighborhood (inverseImage i p) where
  obj := pullback V.map p
  map := pullback.snd V.map p
  sectionMap := pullback.lift (pullback.fst i p ≫ V.sectionMap) (pullback.snd i p)
    (by rw [Category.assoc, V.square.w, Category.id_comp, pullback.condition])
  etale := by
    let : Etale V.map := V.etale
    infer_instance
  square := by
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback V.map p)
    · simpa only [pullback.lift_fst, inverseImage, ← pullback.condition (f := i) (g := p)] using
        (IsPullback.id_vert (pullback.fst i p)).paste_horiz V.square
    · exact pullback.lift_snd _ _ _

abbrev baseChange {i : Z ⟶ Y} (p : X ⟶ Y) :
    Neighborhood i ⥤ Neighborhood (inverseImage i p) where
  obj := baseChangedNeighborhood p
  map {V W} f :=
    { hom := pullback.lift (pullback.fst V.map p ≫ f.hom) (pullback.snd V.map p)
        (by rw [Category.assoc, f.commBase, pullback.condition])
      commBase := pullback.lift_snd _ _ _
      commCenter := by
        apply pullback.hom_ext
        · simp only [baseChangedNeighborhood, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc, f.commCenter]
        · simp only [baseChangedNeighborhood, Category.assoc, pullback.lift_snd] }
  map_id V := by
    apply Neighborhood.Hom.ext
    apply pullback.hom_ext <;>
      simp only [Neighborhood.id_hom, Category.id_comp, Category.comp_id,
        pullback.lift_fst, pullback.lift_snd]
  map_comp f g := by
    apply Neighborhood.Hom.ext
    apply pullback.hom_ext <;>
      simp only [Neighborhood.comp_hom, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc]

abbrev Stages (i : Z ⟶ Y) (p : X ⟶ Y) :=
  Comma (𝟭 (Neighborhood (inverseImage i p))) (baseChange (i := i) p)

abbrev sourceStages (i : Z ⟶ Y) (p : X ⟶ Y) : Stages i p ⥤ Scheme.{u} :=
  Comma.fst _ _ ⋙ Neighborhood.forget (inverseImage i p)

abbrev targetStages (i : Z ⟶ Y) (p : X ⟶ Y) : Stages i p ⥤ Scheme.{u} :=
  Comma.snd _ _ ⋙ Neighborhood.forget i

def toBaseChange (i : Z ⟶ Y) (p : X ⟶ Y) :
    baseChange (i := i) p ⋙ Neighborhood.forget (inverseImage i p) ⟶
      Neighborhood.forget i where
  app V := pullback.fst V.map p
  naturality _ _ f := by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    exact pullback.lift_fst _ _ _

abbrev stageMap (i : Z ⟶ Y) (p : X ⟶ Y) : sourceStages i p ⟶ targetStages i p where
  app j := j.hom.hom ≫ pullback.fst j.right.map p
  naturality a b f := by
    have h : f.left.hom ≫ b.hom.hom = a.hom.hom ≫ ((baseChange p).map f.right).hom :=
      congrArg Neighborhood.Hom.hom f.w
    change f.left.hom ≫ (b.hom.hom ≫ pullback.fst b.right.map p) =
      (a.hom.hom ≫ pullback.fst a.right.map p) ≫ f.right.hom
    simp only [← Category.assoc]
    rw [h, Category.assoc]
    have hn : ((baseChange p).map f.right).hom ≫ pullback.fst b.right.map p =
        pullback.fst a.right.map p ≫ f.right.hom := (toBaseChange i p).naturality f.right
    rw [hn, ← Category.assoc]

abbrev henselImageCone {i : Z ⟶ Y} {p : X ⟶ Y}
    (xH : Cone (Neighborhood.forget (inverseImage i p))) : Cone (Neighborhood.forget i) :=
    { pt := xH.pt
      π := (xH.whisker (baseChange p)).π ≫ toBaseChange i p }

abbrev henselMap {i : Z ⟶ Y} {p : X ⟶ Y}
    (xH : Cone (Neighborhood.forget (inverseImage i p)))
    {yH : Cone (Neighborhood.forget i)} (hy : IsLimit yH) : xH.pt ⟶ yH.pt :=
  hy.lift (henselImageCone xH)

abbrev fiberStages {i : Z ⟶ Y} {p : X ⟶ Y}
    (yH : Cone (Neighborhood.forget i)) {T : Scheme.{u}} (t : T ⟶ yH.pt) :
    Stages i p ⥤ Scheme.{u} where
  obj j := pullback ((stageMap i p).app j) (t ≫ yH.π.app j.right)
  map {j k} f := pullback.lift
    (pullback.fst _ _ ≫ (sourceStages i p).map f) (pullback.snd _ _) (by
      rw [Category.assoc, (stageMap i p).naturality f, ← Category.assoc,
        pullback.condition]
      simp only [Category.assoc]
      rw [← yH.w f.right]
      rfl)
  map_id j := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.id_comp]
      change _ ≫ 𝟙 _ = _
      exact Category.comp_id _
    · simp only [pullback.lift_snd, Category.id_comp]
  map_comp f g := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
        pullback.lift_fst, Functor.map_comp, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]

def fiberCone {i : Z ⟶ Y} {p : X ⟶ Y}
    (xH : Cone (Neighborhood.forget (inverseImage i p)))
    {yH : Cone (Neighborhood.forget i)} (hy : IsLimit yH)
    {T : Scheme.{u}} (t : T ⟶ yH.pt) : Cone (fiberStages (p := p) yH t) where
  pt := pullback (henselMap xH hy) t
  π :=
    { app := fun j => pullback.lift (pullback.fst _ _ ≫ xH.π.app j.left)
        (pullback.snd _ _) (by
          change (pullback.fst (henselMap xH hy) t ≫ xH.π.app j.left) ≫
            (j.hom.hom ≫ pullback.fst j.right.map p) =
            pullback.snd (henselMap xH hy) t ≫ (t ≫ yH.π.app j.right)
          have hn : xH.π.app j.left ≫ j.hom.hom =
              xH.π.app ((baseChange p).obj j.right) := xH.w j.hom
          have hh : henselMap xH hy ≫ yH.π.app j.right =
              xH.π.app ((baseChange p).obj j.right) ≫ pullback.fst j.right.map p :=
            hy.fac (henselImageCone xH) j.right
          rw [Category.assoc, ← Category.assoc (xH.π.app j.left), hn, ← hh,
            ← Category.assoc, pullback.condition, Category.assoc])
      naturality := by
        intro j k f
        apply pullback.hom_ext
        · simp only [Functor.const_obj_map, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc]
          exact congrArg (fun h => pullback.fst (henselMap xH hy) t ≫ h) (xH.w f.left).symm
        · simp only [Functor.const_obj_map, Category.assoc, pullback.lift_snd]
          exact Category.id_comp _ }

abbrev line (Y : Scheme.{u}) := AffineSpace (ULift.{u} PUnit) Y

abbrev lineProjection (Y : Scheme.{u}) : line Y ⟶ Y :=
  pullback.fst (terminal.from Y)
    (terminal.from (Spec (CommRingCat.of (MvPolynomial (ULift.{u} PUnit) (ULift.{u} ℤ)))))

theorem main : ∀ {Z Y : Scheme.{u}} (i : Z ⟶ Y), IsClosedImmersion i →
    ∀ (xH : Cone (Neighborhood.forget (inverseImage i (lineProjection Y))))
      (yH : Cone (Neighborhood.forget i)), IsLimit xH → ∀ (hy : IsLimit yH) (y : yH.pt),
    Nonempty (IsLimit (fiberCone xH hy (yH.pt.fromSpecResidueField y))) := by
  sorry

end

end OMA.S_mo_230080
