import Mathlib

/-!
# Does the fundamental group identify group structure on subvarieties of products of curves?

Source: https://mathoverflow.net/questions/199830
Credit: @qadmium
Conventions: integral locally closed subvariety, étale fundamental groups, no ramification bound.
By Stacks 0BQ8 and 03SF the components of each pullback are the cosets of the image in a
product of finite abelian quotients. These products are cofinal, and the image is compact.
The commutative algebraic group need not be proper.
-/

namespace OMA.S_mo_199830

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped MonObj

noncomputable section

abbrev Space (k : Type) [Field k] := Over (Spec (CommRingCat.of k))
abbrev Point (k : Type) [Field k] : Space k := Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable {k : Type} [Field k] {n : ℕ}

def Variety (X : Space k) : Prop :=
  IsIntegral X.left ∧ IsSeparated X.hom ∧ QuasiCompact X.hom ∧ LocallyOfFiniteType X.hom

def SmoothCurve (C : Space k) : Prop :=
  Variety C ∧ Smooth C.hom ∧ topologicalKrullDim C.left = 1

def AbelianGaloisCover {D C : Space k} (p : D ⟶ C) : Prop :=
  IsFinite p.left ∧ Etale p.left ∧ Surjective p.left ∧ ConnectedSpace D.left ∧
  (∀ u v : D ≅ D, u.hom ≫ p = p → v.hom ≫ p = p → u.hom ≫ v.hom = v.hom ≫ u.hom) ∧
  ∀ x y : Point k ⟶ D, x ≫ p = y ≫ p →
    ∃ u : D ≅ D, u.hom ≫ p = p ∧ x ≫ u.hom = y

variable {X : Space k} {C : Fin n → Space k}

def InfiniteIndex (f : ∀ i, X ⟶ C i) : Prop :=
  ∀ N : ℕ, ∃ (D : Fin n → Space k) (p : ∀ i, D i ⟶ C i),
    (∀ i, AbelianGaloisCover (p i)) ∧
    let Y := pullback (Limits.Pi.lift f) (Limits.Pi.map p)
    Nonempty (Fin (N + 1) ↪ _root_.ConnectedComponents Y.left)

def GroupRelation (f : ∀ i, X ⟶ C i) : Prop :=
  ∃ (G : CommGrp (Space k)) (g : ∀ i, C i ⟶ G.X),
    IsSeparated G.X.hom ∧ QuasiCompact G.X.hom ∧ Smooth G.X.hom ∧
    0 < topologicalKrullDim G.X.left ∧
    (∃ (i : Fin n) (x y : Point k ⟶ C i), x ≫ g i ≠ y ≫ g i) ∧
    (∏ i, f i ≫ g i) = 1

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
    let K := AlgebraicClosure (ZMod p)
    ∀ (n : ℕ) (C : Fin n → Space K) (X : Space K) (f : ∀ i, X ⟶ C i),
      (∀ i, SmoothCurve (C i)) → Variety X → IsImmersion (Limits.Pi.lift f).left →
      InfiniteIndex f → GroupRelation f := by
  sorry

end

end OMA.S_mo_199830
