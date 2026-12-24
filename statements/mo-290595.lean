import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# MO 290595: On representable abelian sheaves vs abelian sheaves

Source: https://mathoverflow.net/questions/290595

Given a scheme `S`, consider the big étale site `(Sch/S)_Ét` (`Scheme.etaleTopology.over S`)
and the category `AbSheaf S` of abelian sheaves on `(Sch/S)_Ét`. For a short exact sequence
`0 → A₁ → A → A₂ → 0` in `AbSheaf S` with `A` representable (by a scheme or by an algebraic
space over `S`), the question asks:
1. Are `A₁` and `A₂` representable?
2. Are `A₁ → A` and `A → A₂` representable, the former by a closed immersion?
3. Conversely, if `A₁` and `A₂` are representable, is `A` representable?
   (True for algebraic spaces by fppf-locality, Stacks Project Tag 04SK; false for schemes.)
4. In other words, is the full subcategory of representable abelian sheaves a weak Serre
   subcategory of `AbSheaf S`?

We formalize every affirmative claim in (1), (2), and (4) — closure under cokernels, a
necessary condition for being a weak Serre subcategory — in both the schematic and
algebraic-space settings, and form their disjunction in `main`. Thus a disproof `¬ main`
simultaneously refutes `A₁`-representability, `A₂`-representability, representability of
`A₁ → A` (a fortiori by a closed immersion), representability of `A → A₂`, and closure
under cokernels (hence the weak Serre subcategory property), for both schemes and
algebraic spaces over `S`.
-/

namespace OMA.S_mo_290595

open CategoryTheory AlgebraicGeometry Opposite Limits

/-- The big étale Grothendieck topology on `Over S` (`(Sch/S)_Ét`). -/
abbrev bigEtale (S : Scheme.{0}) : GrothendieckTopology (Over S) :=
  Scheme.etaleTopology.over S

/-- The category of abelian sheaves on the big étale site `(Sch/S)_Ét`. -/
abbrev AbSheaf (S : Scheme.{0}) :=
  Sheaf (bigEtale S) AddCommGrpCat.{0}

/-- The underlying `Type`-valued presheaf of an abelian sheaf on `(Sch/S)_Ét`. -/
abbrev underlying {S : Scheme.{0}} (F : AbSheaf S) : (Over S)ᵒᵖ ⥤ Type 0 :=
  F.obj ⋙ forget AddCommGrpCat.{0}

/-- The underlying morphism of `Type`-valued presheaves induced by a morphism of abelian
sheaves. -/
abbrev underlyingMap {S : Scheme.{0}} {F G : AbSheaf S} (φ : F ⟶ G) :
    underlying F ⟶ underlying G :=
  Functor.whiskerRight φ.hom (forget AddCommGrpCat.{0})

/-- A presheaf on `Over S` is representable by a scheme over `S`. -/
def IsSchemeRepresentable {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type 0) : Prop :=
  ∃ X : Over S, Nonempty (yoneda.obj X ≅ F)

/-- A morphism of presheaves on `Over S` is representable by schemes with morphism property
`P` (Stacks Project Tag 0023 / 02WB). -/
def IsRepBySchemesWith {S : Scheme.{0}} (P : MorphismProperty Scheme.{0})
    {F G : (Over S)ᵒᵖ ⥤ Type 0} (φ : F ⟶ G) : Prop :=
  ∀ (T : Over S) (g : yoneda.obj T ⟶ G),
    ∃ (W : Over S) (π₁ : W ⟶ T) (π₂ : yoneda.obj W ⟶ F),
      IsPullback (yoneda.map π₁) π₂ g φ ∧ P π₁.left

/-- A morphism of presheaves on `Over S` is representable by schemes. -/
def IsRepBySchemes {S : Scheme.{0}} {F G : (Over S)ᵒᵖ ⥤ Type 0} (φ : F ⟶ G) : Prop :=
  IsRepBySchemesWith ⊤ φ

/-- A morphism of presheaves on `Over S` is representable by étale surjective morphisms of
schemes. -/
def IsRepEtaleSurj {S : Scheme.{0}} {F G : (Over S)ᵒᵖ ⥤ Type 0} (φ : F ⟶ G) : Prop :=
  IsRepBySchemesWith (@Etale ⊓ @Surjective) φ

/-- A presheaf on `Over S` (in particular an étale sheaf) is representable by an algebraic
space over `S` (Stacks Project Tag 025Y): its diagonal `F ⟶ F × F` is representable by
schemes, and there exists an étale surjective morphism from a scheme `U` to `F` that is
representable by schemes. -/
def IsAlgSpaceRepresentable {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type 0) : Prop :=
  IsRepBySchemes (prod.lift (𝟙 F) (𝟙 F)) ∧
    ∃ (U : Over S) (π : yoneda.obj U ⟶ F), IsRepEtaleSurj π

/-- A morphism of presheaves on `Over S` is representable by algebraic spaces. -/
def IsRepByAlgSpaces {S : Scheme.{0}} {F G : (Over S)ᵒᵖ ⥤ Type 0} (φ : F ⟶ G) : Prop :=
  ∀ (T : Over S) (g : yoneda.obj T ⟶ G),
    IsAlgSpaceRepresentable (pullback g φ)

/-- A short exact sequence `0 → A₁ —i→ A —p→ A₂ → 0` in `AbSheaf S`: `i ≫ p = 0`, `i` is a
kernel of `p`, and `p` is a cokernel of `i` in `AbSheaf S`. -/
def IsShortExact {S : Scheme.{0}} {A₁ A A₂ : AbSheaf S} (i : A₁ ⟶ A) (p : A ⟶ A₂) : Prop :=
  ∃ h : i ≫ p = 0,
    Nonempty (IsLimit (KernelFork.ofι i h)) ∧
      Nonempty (IsColimit (CokernelCofork.ofπ p h))

/-- Question 1(a) (schemes): in every short exact sequence `0 → A₁ → A → A₂ → 0` with `A`
scheme-representable, `A₁` is scheme-representable. -/
def Q1a_Schemes : Prop :=
  ∀ (S : Scheme.{0}) (A₁ A A₂ : AbSheaf S) (i : A₁ ⟶ A) (p : A ⟶ A₂),
    IsSchemeRepresentable (underlying A) → IsShortExact i p →
      IsSchemeRepresentable (underlying A₁)

/-- Question 1(b) (schemes): in every short exact sequence `0 → A₁ → A → A₂ → 0` with `A`
scheme-representable, `A₂` is scheme-representable. -/
def Q1b_Schemes : Prop :=
  ∀ (S : Scheme.{0}) (A₁ A A₂ : AbSheaf S) (i : A₁ ⟶ A) (p : A ⟶ A₂),
    IsSchemeRepresentable (underlying A) → IsShortExact i p →
      IsSchemeRepresentable (underlying A₂)

/-- Question 1(a) (algebraic spaces): in every short exact sequence `0 → A₁ → A → A₂ → 0`
with `A` representable by an algebraic space, `A₁` is representable by an algebraic space. -/
def Q1a_AlgSpaces : Prop :=
  ∀ (S : Scheme.{0}) (A₁ A A₂ : AbSheaf S) (i : A₁ ⟶ A) (p : A ⟶ A₂),
    IsAlgSpaceRepresentable (underlying A) → IsShortExact i p →
      IsAlgSpaceRepresentable (underlying A₁)

/-- Question 1(b) (algebraic spaces): in every short exact sequence `0 → A₁ → A → A₂ → 0`
with `A` representable by an algebraic space, `A₂` is representable by an algebraic space. -/
def Q1b_AlgSpaces : Prop :=
  ∀ (S : Scheme.{0}) (A₁ A A₂ : AbSheaf S) (i : A₁ ⟶ A) (p : A ⟶ A₂),
    IsAlgSpaceRepresentable (underlying A) → IsShortExact i p →
      IsAlgSpaceRepresentable (underlying A₂)

/-- Question 2(a) (schemes): in every short exact sequence `0 → A₁ → A → A₂ → 0` with `A`
scheme-representable, `A₁ → A` is representable by schemes (a fortiori if by closed
immersions). -/
def Q2a_Schemes : Prop :=
  ∀ (S : Scheme.{0}) (A₁ A A₂ : AbSheaf S) (i : A₁ ⟶ A) (p : A ⟶ A₂),
    IsSchemeRepresentable (underlying A) → IsShortExact i p →
      IsRepBySchemes (underlyingMap i)

/-- Question 2(b) (schemes): in every short exact sequence `0 → A₁ → A → A₂ → 0` with `A`
scheme-representable, `A → A₂` is representable by schemes. -/
def Q2b_Schemes : Prop :=
  ∀ (S : Scheme.{0}) (A₁ A A₂ : AbSheaf S) (i : A₁ ⟶ A) (p : A ⟶ A₂),
    IsSchemeRepresentable (underlying A) → IsShortExact i p →
      IsRepBySchemes (underlyingMap p)

/-- Question 2(a) (algebraic spaces): in every short exact sequence `0 → A₁ → A → A₂ → 0`
with `A` representable by an algebraic space, `A₁ → A` is representable by algebraic
spaces. -/
def Q2a_AlgSpaces : Prop :=
  ∀ (S : Scheme.{0}) (A₁ A A₂ : AbSheaf S) (i : A₁ ⟶ A) (p : A ⟶ A₂),
    IsAlgSpaceRepresentable (underlying A) → IsShortExact i p →
      IsRepByAlgSpaces (underlyingMap i)

/-- Question 2(b) (algebraic spaces): in every short exact sequence `0 → A₁ → A → A₂ → 0`
with `A` representable by an algebraic space, `A → A₂` is representable by algebraic
spaces. -/
def Q2b_AlgSpaces : Prop :=
  ∀ (S : Scheme.{0}) (A₁ A A₂ : AbSheaf S) (i : A₁ ⟶ A) (p : A ⟶ A₂),
    IsAlgSpaceRepresentable (underlying A) → IsShortExact i p →
      IsRepByAlgSpaces (underlyingMap p)

/-- Question 4 (schemes): the full subcategory of scheme-representable abelian sheaves is
closed under cokernels in `AbSheaf S` (necessary for being a weak Serre subcategory). -/
def Q4_CokerClosed_Schemes : Prop :=
  ∀ (S : Scheme.{0}) (A B C : AbSheaf S) (f : A ⟶ B) (π : B ⟶ C) (h : f ≫ π = 0),
    IsSchemeRepresentable (underlying A) → IsSchemeRepresentable (underlying B) →
      Nonempty (IsColimit (CokernelCofork.ofπ π h)) →
        IsSchemeRepresentable (underlying C)

/-- Question 4 (algebraic spaces): the full subcategory of algebraic-space-representable
abelian sheaves is closed under cokernels in `AbSheaf S` (necessary for being a weak Serre
subcategory). -/
def Q4_CokerClosed_AlgSpaces : Prop :=
  ∀ (S : Scheme.{0}) (A B C : AbSheaf S) (f : A ⟶ B) (π : B ⟶ C) (h : f ≫ π = 0),
    IsAlgSpaceRepresentable (underlying A) → IsAlgSpaceRepresentable (underlying B) →
      Nonempty (IsColimit (CokernelCofork.ofπ π h)) →
        IsAlgSpaceRepresentable (underlying C)

/-- Disjunction of all affirmative sub-claims in Questions 1, 2, and 4 for both schemes
and algebraic spaces. A disproof `¬ main` simultaneously refutes every one of them. -/
theorem main :
    Q1a_Schemes ∨ Q1b_Schemes ∨ Q1a_AlgSpaces ∨ Q1b_AlgSpaces ∨
      Q2a_Schemes ∨ Q2b_Schemes ∨ Q2a_AlgSpaces ∨ Q2b_AlgSpaces ∨
      Q4_CokerClosed_Schemes ∨ Q4_CokerClosed_AlgSpaces := by
  sorry

end OMA.S_mo_290595
