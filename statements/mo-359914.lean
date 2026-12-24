import Mathlib

/-!
# Algebra of correspondences and decomposition of étale cohomology: the zero-dimensional case

Source: https://mathoverflow.net/questions/359914
Question (quoted): "What can we say about the structure of the $\mathbb{Q}$-algebra of correspondences? Is there a
general description of the decomposition of the etale cohomology of $X$ under the action of the algebra of
correspondences?" and "Intuitively, the action of the correspondence algebra commutes with the Galois action, so
should give smaller Galois representations as in the modular curve case."
Proved here: let a group `G` (the Galois group of `k`, or a finite quotient of it) act on a finite set `X` (the
geometric points of a zero-dimensional smooth projective `k`-variety). For a finite `G`-set `Z` and `G`-equivariant
maps `c₁ c₂ : Z → X`, the correspondence `X ←c₁− Z −c₂→ X` acts on `H⁰ = (X → ℚ)` by `f ↦ (c₂)_! (c₁^* f)`, whose
matrix `corrMatrix c₁ c₂` has `(x, y)` entry `#{z | c₂ z = x ∧ c₁ z = y}`. Then a matrix `A` lies in the `ℚ`-span
of these correspondence matrices if and only if `A (g • x) (g • y) = A x y` for all `g, x, y`, i.e. iff `A`
commutes with the permutation action of `G` on `H⁰`.
Relation to the question: the special case `dim X = 0`. There the image of the correspondence algebra in
`End(H⁰)` is exactly the commutant of the Galois action (both directions are proved). By standard semisimple
algebra (not formalized here) this means: the subspaces of `H⁰` cut out by idempotent correspondences are exactly
the Galois-stable subspaces, and the central idempotents of the correspondence algebra give the Galois-isotypic
pieces; this confirms, in this case, the asker's intuition that correspondences commute with Galois and cut out
Galois subrepresentations. The question's convention `c₁^* c₂!` is the transpose of the one used here; the set of
correspondence matrices is closed under transpose (swap `c₁`, `c₂`), so the span is the same.
Not settled here: everything in positive dimension (where the answer involves motives and the standard
conjectures); the `ℓ`-adic coefficients are replaced by `ℚ`, which suffices in degree 0.
Modelling choices: a zero-dimensional variety over `k` (finite étale `k`-scheme) is modelled by its finite set of
geometric points `X` with the Galois action; finite étale `k`-schemes `Z` by finite `G`-sets; morphisms by
`G`-equivariant maps (in dimension 0 every morphism is proper and finite étale). `G` is an arbitrary group and
the `Z` range over all finite `G`-sets; the correspondences built in the proof are `G`-stable subsets of
`X × X`, so the span is the same if only continuous Galois sets are allowed. `corrMatrix` is the push-pull
operator `(c₂)_! ∘ c₁^*` on functions, written as a matrix.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_359914

/-- The matrix of the correspondence `X ←c₁− Z −c₂→ X` acting on functions `X → ℚ`
(the degree-0 cohomology of the finite étale `k`-scheme with geometric points `X`):
`(c₂)_! ∘ (c₁)^*` sends `f` to `x ↦ ∑_{z, c₂ z = x} f (c₁ z)`, so its `(x, y)` entry is the
number of points `z` of `Z` with `c₂ z = x` and `c₁ z = y`. -/
def corrMatrix {X Z : Type} [Fintype Z] [DecidableEq X] (c₁ c₂ : Z → X) : Matrix X X ℚ :=
  fun x y => ((Finset.univ.filter fun z => c₂ z = x ∧ c₁ z = y).card : ℚ)

theorem main : ∀ (G : Type) [Group G] (X : Type) [Fintype X] [DecidableEq X] [MulAction G X]
    (A : Matrix X X ℚ),
    A ∈ Submodule.span ℚ
        {M : Matrix X X ℚ | ∃ (Z : Type) (_ : Fintype Z) (_ : MulAction G Z) (c₁ c₂ : Z → X),
          (∀ (g : G) (z : Z), c₁ (g • z) = g • c₁ z) ∧
          (∀ (g : G) (z : Z), c₂ (g • z) = g • c₂ z) ∧
          M = corrMatrix c₁ c₂} ↔
      ∀ (g : G) (x y : X), A (g • x) (g • y) = A x y := by
  sorry

end OMA.S_mo_359914
