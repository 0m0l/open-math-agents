import Mathlib

/-!
# $X$-points of reductive group schemes, if $X$ is a proper smooth curve over a finite field

Source: https://mathoverflow.net/questions/178130 (Question Mark, 9 August 2014)
Credit: @sobrien032

Question. Let $X$ be a connected proper smooth curve over a finite field (so the generic point of $X$ is the spectrum of a global field $K$), and let $G \rightarrow X$ be an affine $X$-group scheme of finite type. Is $G(X)$ finite?

`main` states the affirmative answer for every affine group scheme of finite type over the curve.

Conventions:
* The finite field is an arbitrary field `k` with `Finite k`. The structure morphism
  `p : X ⟶ Spec k` is proper and smooth in the scheme-theoretic sense. A curve has Krull
  dimension one. Connectedness refers to `X` itself, allowing constant-field extensions.
* `GrpObj G` uses the Cartesian monoidal structure of the category of schemes over `X`.
  Its structure map is affine and locally of finite type. Affine morphisms are quasi-compact,
  so these hypotheses express an affine morphism of finite type.
* `Sections G.hom` is the type of maps `s : X ⟶ G.left` whose composition with the structure
  map is the identity on `X`. Finiteness is that of the whole section group.
* The parenthetical about the global function field describes a consequence of the curve
  hypotheses. The reductive case is an allowance for restricted answers, and the
  generic-fiber closure is a suggested proof reduction. The formal claim expresses the
  full question. The higher-dimensional follow-up appears in the comments.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace OMA.S_mo_178130

/-- The (X)-points of a scheme over (X), as its sections over the identity of (X). -/
abbrev Sections {X Y : Scheme.{u}} (f : Y ⟶ X) := {s : X ⟶ Y // s ≫ f = 𝟙 X}

/-- An affine group scheme of finite type over a connected proper smooth curve over a finite field
has finitely many sections. -/
theorem main : ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) [ConnectedSpace X]
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] [Smooth p],
    topologicalKrullDim X = 1 →
    ∀ (G : Over X) [GrpObj G] [IsAffineHom G.hom] [LocallyOfFiniteType G.hom],
      Finite (Sections G.hom) := by
  sorry

end OMA.S_mo_178130
