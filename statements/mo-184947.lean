import Mathlib

/-!
# Picard scheme of varieties over imperfect fields

Source: https://mathoverflow.net/questions/184947
Credit: @qadmium
The three universal assertions record the general question and its normal and
smooth variants. Normality concerns the original local rings, not geometric
normality. Stacks Project 0B9L: the Picard functor is the fppf sheafification.
Line bundles give equal classes exactly when locally isomorphic on the base
in this topology; every class locally comes from a line bundle. Multiplication
is induced by tensor product. By Tag 01J3, a reduced closed subgroup with the
underlying set of the identity component must be its reduced subscheme.
-/

namespace OMA.S_mo_184947

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory CartesianMonoidalCategory

universe u

section
variable {X : Scheme.{u}}

abbrev Pairing (A B C : X.Modules) :=
  ∀ U : X.Opens, Γ(A, U) →ₗ[Γ(X, U)] Γ(B, U) →ₗ[Γ(X, U)] Γ(C, U)

def Compatible {A B C : X.Modules} (p : Pairing A B C) : Prop :=
  ∀ (U V : X.Opens) (i : V ≤ U) (x : Γ(A, U)) (y : Γ(B, U)),
    C.presheaf.map (homOfLE i).op (p U x y) =
      p V (A.presheaf.map (homOfLE i).op x) (B.presheaf.map (homOfLE i).op y)

def IsSheafTensor (A B T : X.Modules) : Prop :=
  ∃ p : Pairing A B T, Compatible p ∧
    ∀ (C : X.Modules) (q : Pairing A B C), Compatible q →
      ∃! f : T ⟶ C, ∀ (U : X.Opens) (x : Γ(A, U)) (y : Γ(B, U)),
        f.app U (p U x y) = q U x y

end

def Line {Y : Scheme.{u}} (L : Y.Modules) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∃ s : Γ(L, U),
    ∀ (V : Y.Opens) (i : V ≤ U),
      Function.Bijective (fun a : Γ(Y, V) => a • L.presheaf.map (homOfLE i).op s)

variable {S : Scheme.{u}}

def LocallyAt {U T : Over S} (f : U ⟶ T) (t : T.left) : Prop :=
  AlgebraicGeometry.Flat f.left ∧ LocallyOfFinitePresentation f.left ∧ t ∈ Set.range f.left

def RepresentsPic (X : Over S) (P : CommGrp (Over S)) : Prop :=
  LocallyOfFiniteType P.X.hom ∧
  ∃ c : ∀ T : Over S, (X ⨯ T).left.Modules → (T ⟶ P.X),
    (∀ (T U : Over S) (f : U ⟶ T) (L : (X ⨯ T).left.Modules), Line L →
      c U ((Scheme.Modules.pullback (prod.map (𝟙 X) f).left).obj L) = f ≫ c T L) ∧
    (∀ (T : Over S) (L M N : (X ⨯ T).left.Modules), Line L → Line M → Line N →
      IsSheafTensor L M N → c T N = CartesianMonoidalCategory.lift (c T L) (c T M) ≫
        MonObj.mul) ∧
    (∀ (T : Over S) (L M : (X ⨯ T).left.Modules), Line L → Line M →
      (c T L = c T M ↔ ∀ t : T.left, ∃ (U : Over S) (f : U ⟶ T), LocallyAt f t ∧
        let F := Scheme.Modules.pullback (prod.map (𝟙 X) f).left
        Nonempty (F.obj L ≅ F.obj M))) ∧
    ∀ (T : Over S) (a : T ⟶ P.X) (t : T.left), ∃ (U : Over S) (f : U ⟶ T),
      LocallyAt f t ∧ ∃ L : (X ⨯ U).left.Modules, Line L ∧ c U L = f ≫ a

def ReductionIsSubgroup (P : CommGrp (Over S)) : Prop :=
  let e : Over.mk (𝟙 S) ⟶ P.X :=
    CartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) ≫ MonObj.one
  ∃ (H : CommGrp (Over S)) (ι : H ⟶ P),
    let i : H.X ⟶ P.X := (CommGrp.forget (Over S)).map ι
    IsReduced H.X.left ∧ IsClosedImmersion i.left ∧
      ∀ s : S, Set.range i.left = connectedComponent (e.left s)

def PicardQuestion (condition : ∀ {S : Scheme.{u}}, Over S → Prop) : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k))),
    condition X →
    ∀ P : CommGrp (Over (Spec (CommRingCat.of k))), RepresentsPic X P → ReductionIsSubgroup P

def NormalSource {S : Scheme.{u}} (X : Over S) : Prop :=
  ∀ x : X.left, IsDomain (X.left.presheaf.stalk x) ∧
    IsIntegrallyClosed (X.left.presheaf.stalk x)

theorem main :
    PicardQuestion.{u} (fun {_} X => IsProper X.hom) ∧
    PicardQuestion.{u} (fun {_} X => IsProper X.hom ∧ NormalSource X) ∧
    PicardQuestion.{u} (fun {_} X => IsProper X.hom ∧ Smooth X.hom) := by
  sorry

end OMA.S_mo_184947
