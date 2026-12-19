import Mathlib

namespace OMA.S_mo_269601

open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite
open CategoryTheory.Functor CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.CoGrothendieck

universe u w

abbrev SchemePresheaf := Scheme.{u}ᵒᵖ ⥤ Type u

abbrev StackFunctor := Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, w}

abbrev StackPoint (Y : StackFunctor.{u,w}) (T : Scheme.{u}) :=
  Y.obj ⟨op T⟩

def fppfTopology : GrothendieckTopology Scheme.{u} :=
  Scheme.grothendieckTopology (@Flat ⊓ @LocallyOfFinitePresentation)

def HasGroupoidFibers (Y : StackFunctor.{u,w}) : Prop :=
  ∀ (T : Scheme.{u}) (a b : StackPoint Y T) (g : a ⟶ b), IsIso g

/-- A point of the two-fiber product consists of a map to U and an arrow from
the resulting pullback of x to y. The arrow records both the map to V and the
isomorphism over the test scheme when the fibers are groupoids. -/
def FiberProductPoint {Y : StackFunctor.{u,w}} {U V : Scheme.{u}}
    (x : StackPoint Y U) (y : StackPoint Y V) (T : Scheme.{u}) : Type u :=
  Σ f : T ⟶ U, domainCartesianLift x f ⟶ (⟨V, y⟩ : CoGrothendieck Y)

noncomputable def reindexCartesianLift {Y : StackFunctor.{u,w}} {U S T : Scheme.{u}}
    (x : StackPoint Y U) (h : S ⟶ T) (f : T ⟶ U) (f' : S ⟶ U)
    (e : f' = h ≫ f) : domainCartesianLift x f' ⟶ domainCartesianLift x f :=
  letI := isStronglyCartesian_homCartesianLift x f
  IsStronglyCartesian.map (CoGrothendieck.forget Y) f (cartesianLift x f)
    e (cartesianLift x f')

noncomputable def restrictFiberProductPoint
    {Y : StackFunctor.{u,w}} {U V S T : Scheme.{u}}
    {x : StackPoint Y U} {y : StackPoint Y V}
    (h : S ⟶ T) (a : FiberProductPoint x y T) : FiberProductPoint x y S :=
  ⟨h ≫ a.1, reindexCartesianLift x h a.1 (h ≫ a.1) rfl ≫ a.2⟩

noncomputable def stackFiberProduct {Y : StackFunctor.{u,w}} {U V : Scheme.{u}}
    (x : StackPoint Y U) (y : StackPoint Y V) : SchemePresheaf.{u} where
  obj T := FiberProductPoint x y T.unop
  map h := ↾(restrictFiberProductPoint (x := x) (y := y) h.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro a
    rcases a with ⟨f, α⟩
    change (⟨𝟙 _ ≫ f, reindexCartesianLift x (𝟙 _) f (𝟙 _ ≫ f) rfl ≫ α⟩ :
      FiberProductPoint x y T.unop) = ⟨f, α⟩
    refine Sigma.ext (id_comp f) ?_
    suffices ∀ (f' : T.unop ⟶ U) (e : f' = 𝟙 _ ≫ f),
        HEq (reindexCartesianLift x (𝟙 _) f f' e ≫ α) α from this _ rfl
    intro f' e
    have eq : f' = f := e.trans (id_comp f)
    subst eq
    simp [reindexCartesianLift]
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro a
    rcases a with ⟨f, α⟩
    let g := h.unop
    let i := k.unop
    change (⟨(i ≫ g) ≫ f, reindexCartesianLift x (i ≫ g) f ((i ≫ g) ≫ f) rfl ≫ α⟩ :
      FiberProductPoint x y _) =
        ⟨i ≫ (g ≫ f), reindexCartesianLift x i (g ≫ f) (i ≫ (g ≫ f)) rfl ≫
          (reindexCartesianLift x g f (g ≫ f) rfl ≫ α)⟩
    refine Sigma.ext (assoc i g f) ?_
    suffices ∀ (f' : _ ⟶ U) (e : f' = (i ≫ g) ≫ f),
        HEq (reindexCartesianLift x (i ≫ g) f f' e ≫ α)
          (reindexCartesianLift x i (g ≫ f) (i ≫ (g ≫ f)) rfl ≫
            (reindexCartesianLift x g f (g ≫ f) rfl ≫ α)) from this _ rfl
    intro f' e
    have eq : f' = i ≫ (g ≫ f) := e.trans (assoc i g f)
    subst eq
    apply heq_of_eq
    simp only [reindexCartesianLift, IsStronglyCartesian.map_comp_map_assoc]

noncomputable def stackFiberProductFst {Y : StackFunctor.{u,w}} {U V : Scheme.{u}}
    (x : StackPoint Y U) (y : StackPoint Y V) :
    stackFiberProduct x y ⟶ yoneda.obj U where
  app _ := ↾fun a => a.1
  naturality {_ _} _ := rfl

noncomputable def stackFiberProductSnd {Y : StackFunctor.{u,w}} {U V : Scheme.{u}}
    (x : StackPoint Y U) (y : StackPoint Y V) :
    stackFiberProduct x y ⟶ yoneda.obj V where
  app _ := ↾fun a => a.2.base
  naturality {_ _} h := by
    apply ConcreteCategory.hom_ext
    intro a
    change (reindexCartesianLift x h.unop a.1 (h.unop ≫ a.1) rfl).base ≫ a.2.base =
      h.unop ≫ a.2.base
    congr 1
    let lift := reindexCartesianLift x h.unop a.1 (h.unop ≫ a.1) rfl
    have hLift : (CoGrothendieck.forget Y).IsHomLift h.unop lift := by
      unfold lift reindexCartesianLift
      infer_instance
    exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (CoGrothendieck.forget Y)
      (domainCartesianLift x (h.unop ≫ a.1)) (domainCartesianLift x a.1)
      h.unop lift hLift).symm

def IsEtaleAtlas {A : SchemePresheaf.{u}} {U : Scheme.{u}}
    (a : yoneda.obj U ⟶ A) : Prop :=
  MorphismProperty.presheaf @Etale a ∧ Presheaf.IsLocallySurjective Scheme.etaleTopology a

def IsAlgebraicSpace (A : SchemePresheaf.{u}) : Prop :=
  Presheaf.IsSheaf Scheme.etaleTopology A ∧
    (∀ (U : Scheme.{u}) (a : yoneda.obj U ⟶ A), yoneda.relativelyRepresentable a) ∧
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ A), IsEtaleAtlas a

def SpaceMapLocally (P : MorphismProperty Scheme.{u}) {A : SchemePresheaf.{u}}
    {T : Scheme.{u}} (p : A ⟶ yoneda.obj T) : Prop :=
  ∀ (W : Scheme.{u}) (a : yoneda.obj W ⟶ A) (g : W ⟶ T),
    MorphismProperty.presheaf @Etale a → a ≫ p = yoneda.map g → P g

noncomputable def SpaceMapFinitePresentation {A : SchemePresheaf.{u}}
    {T : Scheme.{u}} (p : A ⟶ yoneda.obj T) : Prop :=
  SpaceMapLocally @LocallyOfFinitePresentation p ∧
    (∀ (V : Scheme.{u}) (_ : IsAffine V) (v : V ⟶ T),
      ∃ (W : Scheme.{u}) (_ : IsAffine W)
        (a : yoneda.obj W ⟶ pullback p (yoneda.map v)), IsEtaleAtlas a) ∧
    MorphismProperty.presheaf @QuasiCompact (pullback.diagonal p)

noncomputable def IsSmoothMapToStack {Y : StackFunctor.{u,w}} {U : Scheme.{u}}
    (x : StackPoint Y U) : Prop :=
  ∀ (T : Scheme.{u}) (y : StackPoint Y T),
    SpaceMapLocally @Smooth (stackFiberProductFst y x)

noncomputable def IsSmoothAtlas {Y : StackFunctor.{u,w}} {U : Scheme.{u}}
    (x : StackPoint Y U) : Prop :=
  IsSmoothMapToStack x ∧
    ∀ (T : Scheme.{u}) (y : StackPoint Y T),
      ∃ (W : Scheme.{u}) (a : yoneda.obj W ⟶ stackFiberProduct y x) (g : W ⟶ T),
        IsEtaleAtlas a ∧ a ≫ stackFiberProductFst y x = yoneda.map g ∧ Surjective g

noncomputable def IsAlgebraicStack (Y : StackFunctor.{u,w}) : Prop :=
  Y.IsStack fppfTopology ∧ HasGroupoidFibers Y ∧
    (∀ (U V : Scheme.{u}) (x : StackPoint Y U) (y : StackPoint Y V),
      IsAlgebraicSpace (stackFiberProduct x y)) ∧
    ∃ (U : Scheme.{u}) (x : StackPoint Y U), IsSmoothAtlas x

noncomputable def IsLocallyNoetherianStack (Y : StackFunctor.{u,w}) : Prop :=
  ∃ (U : Scheme.{u}) (x : StackPoint Y U), IsSmoothAtlas x ∧ IsLocallyNoetherian U

noncomputable def IsFlatAndFinitelyPresented {Y : StackFunctor.{u,w}} {X : Scheme.{u}}
    (f : StackPoint Y X) : Prop :=
  ∀ (T : Scheme.{u}) (y : StackPoint Y T),
    SpaceMapLocally @Flat (stackFiberProductSnd f y) ∧
      SpaceMapFinitePresentation (stackFiberProductSnd f y)

/--
Sam, https://mathoverflow.net/questions/269601

If a scheme X has a flat, finitely presented morphism to a locally Noetherian
algebraic stack Y, then X is locally Noetherian.

The question refers to the Stacks Project for algebraic stacks. The definition
uses fppf descent for groupoids, diagonal representable by algebraic spaces,
and a smooth surjective scheme atlas. A morphism from X corresponds to an
object of Y over X. Flatness and finite presentation are tested after base
change by schemes. The phrase finitely presented includes local finite
presentation, quasi-compactness and quasi-separatedness.
https://stacks.math.columbia.edu/tag/06Q2

For the locally Noetherian alternative in the first sentence, the target
has a smooth surjective atlas by a locally Noetherian scheme. Marc Hoyois
uses this criterion in the thread. It is equivalent to the question’s
condition on all smooth affine scheme maps, read as a local condition.
https://mathoverflow.net/questions/269601#comment666817_269601

As a check on the scheme case, I enumerated the ideals on both sides of
the coordinate maps F₂ → F₂², F₃² → F₃ and F₂² → F₂³. The counts
(2, 4), (4, 2) and (4, 8) agreed with the subsets of field factors.
The corresponding component ranks are (2), (1, 0) and (2, 1).

Not stated here: the global Noetherian alternative, for which the Stacks
Project uses additional quasi-compactness and quasi-separatedness, and the
conditional request for a counterexample, since the local implication holds.
-/
theorem main : ∀ (Y : StackFunctor.{u,w}) (X : Scheme.{u}) (f : StackPoint Y X),
    IsAlgebraicStack Y → IsLocallyNoetherianStack Y →
      IsFlatAndFinitelyPresented f → IsLocallyNoetherian X := by
  sorry

end OMA.S_mo_269601
