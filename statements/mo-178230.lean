import Mathlib

/-!
# Is a semiabelian algebraic space a scheme?

Source: https://mathoverflow.net/questions/178230
Credit: @qadmium
Conventions: Stacks Project, Tags 025X, 03E2, 03HC, 03ZB. A quasi-compact smooth atlas over each affine base change gives smoothness and quasi-compactness. The closed diagonal gives separatedness, hence quasi-separatedness. Together these give finite presentation. Over an algebraically closed field the torus splits, with rank chosen separately for each geometric fiber.
-/

namespace OMA.S_mo_178230

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

universe u

abbrev Groups (S : Scheme.{u}) := (Over S)ᵒᵖ ⥤ CommGrpCat.{u}

variable {S : Scheme.{u}}

abbrev points (F : Groups S) : (Over S)ᵒᵖ ⥤ Type u := F ⋙ forget _

abbrev restrictTo {T : Scheme.{u}} (F : Groups S) (s : T ⟶ S) : Groups T :=
  (Over.map s).op ⋙ F

def ClosedDiagonal (F : Groups S) : Prop :=
  ∀ (X : Over S) (x y : F.obj (op X)),
    ∃ (Z : Over S) (i : Z ⟶ X), IsClosedImmersion i.left ∧
      ∀ (Y : Over S) (f : Y ⟶ X),
        F.map f.op x = F.map f.op y ↔ ∃ g : Y ⟶ Z, g ≫ i = f

def HasAtlas (F : Groups S) : Prop :=
  ∃ (U : Over S) (a : yoneda.obj U ⟶ points F),
    Smooth U.hom ∧ QuasiCompact U.hom ∧
    ∀ (X : Over S) (x : yoneda.obj X ⟶ points F),
      ∃ (V : Over S) (p : V ⟶ X) (q : V ⟶ U),
        Etale p.left ∧ Surjective p.left ∧ IsPullback (yoneda.map p) (yoneda.map q) x a

def AbelianVariety (B : Groups S) : Prop :=
  ∃ Y : Over S, Nonempty (yoneda.obj Y ≅ points B) ∧
    Smooth Y.hom ∧ IsProper Y.hom ∧ GeometricallyIntegral Y.hom

def LocallyOnto {G B : Groups S} (π : G ⟶ B) : Prop :=
  ∀ (X : Over S) (b : B.obj (op X)),
    ∃ (Y : Over S) (f : Y ⟶ X) (y : G.obj (op Y)),
      Flat f.left ∧ LocallyOfFinitePresentation f.left ∧ Surjective f.left ∧
      π.app (op Y) y = B.map f.op b

def SplitTorusKernel {G B : Groups S} (π : G ⟶ B) : Prop :=
  ∃ (r : ℕ) (ι : ∀ X : Over S, (Fin r → (Γ(X.left, ⊤))ˣ) →* G.obj (op X)),
    (∀ X, Function.Injective (ι X) ∧ (ι X).range = (π.app (op X)).hom.ker) ∧
    ∀ (X Y : Over S) (f : Y ⟶ X) (t : Fin r → (Γ(X.left, ⊤))ˣ),
      G.map f.op (ι X t) = ι Y (fun i => Units.map f.left.appTop.hom.toMonoidHom (t i))

def SemiabelianFiber (G : Groups S) : Prop :=
  ∃ (B : Groups S) (π : G ⟶ B), AbelianVariety B ∧ LocallyOnto π ∧ SplitTorusKernel π

theorem main :
    ∀ (T : Scheme.{u}) (F : Groups T),
      Presheaf.IsSheaf (Scheme.fppfTopology.over T) (points F) →
      ClosedDiagonal F →
      (∀ (U : Scheme.{u}) (s : U ⟶ T), IsAffine U → HasAtlas (restrictTo F s)) →
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (p : Spec (CommRingCat.of K) ⟶ T),
        SemiabelianFiber (restrictTo F p)) →
      (points F).IsRepresentable := by
  sorry

end OMA.S_mo_178230
