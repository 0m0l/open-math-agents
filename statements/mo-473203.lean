import Mathlib

/-!
# The Barr–Kock lemma for regular 2-categories

Source: https://mathoverflow.net/questions/473203/the-barr-kock-lemma-for-regular-2-categories

Weak pullbacks are iso-comma objects. Both comma-kernel endpoints are covered.
The only regularity properties needed are the existence of weak pullbacks and
stability of ESO under them.
-/

open CategoryTheory

namespace BarrKockLocal

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {A : Type u₁} {B : Type u₂} {X : Type u₃} {Y : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} X] [Category.{v₄} Y]
  {F : A ⥤ X} {U : A ⥤ B} {G : B ⥤ Y} {S : X ⥤ Y}

def shadow (h : U ⋙ G ≅ F ⋙ S) {a a' : A} (φ : F.obj a ⟶ F.obj a') :
    G.obj (U.obj a) ⟶ G.obj (U.obj a') :=
  (h.app a).hom ≫ S.map φ ≫ (h.app a').inv

end BarrKockLocal

open CategoryTheory
open scoped CategoryTheory.Bicategory

namespace OMAProbe473203

open Bicategory

universe u v w

variable {K : Type u} [Bicategory.{w, v} K]

/-- A represented weak square, with its chosen invertible 2-cell. -/
structure WeakSquare {A B Y : K} (f : A ⟶ Y) (g : B ⟶ Y) where
  apex : K
  left : apex ⟶ A
  right : apex ⟶ B
  cell : left ≫ f ≅ right ≫ g

def isoCommaProperty {A B C : Type*} [Category A] [Category B] [Category C]
    (F : A ⥤ C) (G : B ⥤ C) : ObjectProperty (Comma F G) :=
  fun D => IsIso D.hom

abbrev IsoComma {A B C : Type*} [Category A] [Category B] [Category C]
    (F : A ⥤ C) (G : B ⥤ C) :=
  (isoCommaProperty F G).FullSubcategory

variable {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}

def WeakSquare.representedCell (c : WeakSquare f g) (T : K) :
    postcomp T c.left ⋙ postcomp T f ≅ postcomp T c.right ⋙ postcomp T g :=
  associatorNatIsoLeft T c.left f ≪≫
    (postcomposing T c.apex Y).mapIso c.cell ≪≫
      (associatorNatIsoLeft T c.right g).symm

def WeakSquare.representedComma (c : WeakSquare f g) (T : K) :
    (T ⟶ c.apex) ⥤ Comma (postcomp T f) (postcomp T g) where
  obj a := ⟨a ≫ c.left, a ≫ c.right, (c.representedCell T).hom.app a⟩
  map η := {
    left := η ▷ c.left
    right := η ▷ c.right
    w := (c.representedCell T).hom.naturality η }
  map_id a := Comma.hom_ext _ _ (by simp) (by simp)
  map_comp η θ := Comma.hom_ext _ _ (by simp) (by simp)

def WeakSquare.represented (c : WeakSquare f g) (T : K) :
    (T ⟶ c.apex) ⥤ IsoComma (postcomp T f) (postcomp T g) :=
  (isoCommaProperty _ _).lift (c.representedComma T) fun a => by
    change IsIso ((c.representedCell T).hom.app a)
    infer_instance

def WeakSquare.IsPullback (c : WeakSquare f g) : Prop :=
  ∀ T : K, (c.represented T).IsEquivalence

/-- Representably fully faithful 1-cell. -/
def RepresentablyFF {A B : K} (m : A ⟶ B) : Prop :=
  ∀ T : K, (postcomp T m).Full ∧ (postcomp T m).Faithful

/-- Orthogonality to every representably fully faithful 1-cell. Full faithfulness
recovers the unique invertible top triangle from the given square and the bottom triangle. -/
def ESO {A B : K} (e : A ⟶ B) : Prop :=
  ∀ ⦃C D : K⦄ (m : C ⟶ D), RepresentablyFF m →
    ∀ (t : A ⟶ C) (b : B ⟶ D), (e ≫ b ≅ t ≫ m) →
      ∃ j : B ⟶ C, Nonempty (j ≫ m ≅ b)

def StableESO : Prop :=
  ∀ ⦃A B Y : K⦄ (f : A ⟶ Y) (g : B ⟶ Y) (c : WeakSquare f g),
    c.IsPullback → ESO f → ESO c.right

def EquivalentVia {A B : K} (q : A ⟶ B) : Prop :=
  ∃ d : B ⟶ A, Nonempty (q ≫ d ≅ 𝟙 A) ∧ Nonempty (d ≫ q ≅ 𝟙 B)

/-- The chosen cone considered at its own vertex. -/
def WeakSquare.coneObj (c : WeakSquare f g) :
    IsoComma (postcomp c.apex f) (postcomp c.apex g) :=
  ⟨⟨c.left, c.right, c.cell.hom⟩, by
    change IsIso c.cell.hom
    infer_instance⟩

/-- The comparison can be obtained as the preimage of the upper square's cone
under the lower square's represented equivalence at the upper apex. -/
noncomputable def comparison (upper lower : WeakSquare f g)
    (h : lower.IsPullback) : upper.apex ⟶ lower.apex := by
  letI := h upper.apex
  exact (lower.represented upper.apex).inv.obj upper.coneObj

noncomputable def comparisonConeIso (upper lower : WeakSquare f g) (h : lower.IsPullback) :
    (lower.represented upper.apex).obj (comparison upper lower h) ≅ upper.coneObj := by
  letI := h upper.apex
  exact (lower.represented upper.apex).asEquivalence.counitIso.app upper.coneObj

/-- A comparison of cones. The single isomorphism contains the two invertible
leg cells and the equation between their pastings with the two cones' cells. -/
structure Comparison (upper lower : WeakSquare f g) where
  hom : upper.apex ⟶ lower.apex
  coneIso : (lower.represented upper.apex).obj hom ≅ upper.coneObj

noncomputable def chooseComparison (upper lower : WeakSquare f g) (h : lower.IsPullback) :
    Comparison upper lower :=
  ⟨comparison upper lower h, comparisonConeIso upper lower h⟩

def Comparison.leftIso {upper lower : WeakSquare f g} (q : Comparison upper lower) :
    q.hom ≫ lower.left ≅ upper.left :=
  (Comma.fst _ _).mapIso ((isoCommaProperty _ _).ι.mapIso q.coneIso)

def Comparison.rightIso {upper lower : WeakSquare f g} (q : Comparison upper lower) :
    q.hom ≫ lower.right ≅ upper.right :=
  (Comma.snd _ _).mapIso ((isoCommaProperty _ _).ι.mapIso q.coneIso)

end OMAProbe473203

open CategoryTheory

namespace BarrKockLocal

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {A : Type u₁} {B : Type u₂} {X : Type u₃} {Y : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} X] [Category.{v₄} Y]
  {F : A ⥤ X} {U : A ⥤ B} {G : B ⥤ Y} {S : X ⥤ Y}

def mapCommaKernel (h : U ⋙ G ≅ F ⋙ S) : Comma F F ⥤ Comma G G where
  obj c := ⟨U.obj c.left, U.obj c.right, shadow h c.hom⟩
  map η := {
    left := U.map η.left
    right := U.map η.right
    w := by
      change G.map (U.map η.left) ≫ shadow h _ = shadow h _ ≫ G.map (U.map η.right)
      have comp {a a' a'' : A} (φ : F.obj a ⟶ F.obj a') (ψ : F.obj a' ⟶ F.obj a'') :
          shadow h (φ ≫ ψ) = shadow h φ ≫ shadow h ψ := by simp [shadow]
      have map {a a' : A} (φ : a ⟶ a') : shadow h (F.map φ) = G.map (U.map φ) := by
        change h.hom.app a ≫ (F ⋙ S).map φ ≫ h.inv.app a' = (U ⋙ G).map φ
        rw [← h.hom.naturality_assoc]
        simp
      rw [← map η.left, ← map η.right, ← comp, ← comp, η.w] }
  map_id a := Comma.hom_ext _ _ (by simp) (by simp)
  map_comp η θ := Comma.hom_ext _ _ (by simp) (by simp)

inductive Endpoint
  | source
  | target

def Endpoint.proj {C D : Type*} [Category C] [Category D]
    (e : Endpoint) (H : C ⥤ D) : Comma H H ⥤ C :=
  match e with
  | .source => Comma.fst H H
  | .target => Comma.snd H H

def commaKernelComparison (h : U ⋙ G ≅ F ⋙ S) (e : Endpoint) :
    Comma F F ⥤ Comma U (e.proj G) where
  obj c := {
    left := (e.proj F).obj c
    right := (mapCommaKernel h).obj c
    hom := by
      cases e
      · exact 𝟙 (U.obj c.left)
      · exact 𝟙 (U.obj c.right) }
  map η := {
    left := (e.proj F).map η
    right := (mapCommaKernel h).map η
    w := by
      cases e
      · change U.map η.left ≫ 𝟙 _ = 𝟙 _ ≫ U.map η.left
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · change U.map η.right ≫ 𝟙 _ = 𝟙 _ ≫ U.map η.right
        exact (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id a := Comma.hom_ext _ _ (by simp) (by simp)
  map_comp η θ := Comma.hom_ext _ _ (by simp) (by simp)

def kernelComparison (h : U ⋙ G ≅ F ⋙ S) (e : Endpoint) :
    Comma F F ⥤ OMAProbe473203.IsoComma U (e.proj G) :=
  (OMAProbe473203.isoCommaProperty U (e.proj G)).lift
    (commaKernelComparison h e) fun c => by
      cases e
      · change IsIso (𝟙 (U.obj c.left))
        infer_instance
      · change IsIso (𝟙 (U.obj c.right))
        infer_instance


end BarrKockLocal

namespace OMAProbe473203

open Bicategory

universe u v w

variable {K : Type u} [Bicategory.{w, v} K] {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}

def WeakSquare.kernelComparisonAt (c : WeakSquare f g) (T : K)
    (e : BarrKockLocal.Endpoint) :=
  BarrKockLocal.kernelComparison (c.representedCell T) e

end OMAProbe473203

open CategoryTheory

namespace OMAProbe473203

open Bicategory BarrKockLocal

universe u v w

variable {K : Type u} [Bicategory.{w, v} K] {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}

def HasWeakPullbacks (K : Type u) [Bicategory.{w, v} K] : Prop :=
  ∀ {A B Y : K} (f : A ⟶ Y) (g : B ⟶ Y),
    ∃ P : WeakSquare f g, P.IsPullback

end OMAProbe473203

namespace OMA.S_mo_473203
open CategoryTheory OMAProbe473203
universe u v w
variable {K : Type u} [Bicategory.{w, v} K] {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}

theorem main :
    ∀ (upper lower : WeakSquare f g),
      lower.IsPullback → HasWeakPullbacks K → StableESO (K := K) → ESO upper.right →
      ((∀ T, (upper.kernelComparisonAt T .source).IsEquivalence) ∨
        (∀ T, (upper.kernelComparisonAt T .target).IsEquivalence)) →
      ∀ q : Comparison upper lower, EquivalentVia q.hom := by
  sorry

end OMA.S_mo_473203
