import Mathlib

/-!
# Is the realization of a proper map of simplicial spaces proper ?

Source: https://mathoverflow.net/questions/19232
Credit: @bufoproover

Let `m` be a natural number, and let `f : X ⟶ Y` be a map of simplicial
spaces in which every simplex of degree strictly greater than `m` is
degenerate, in both `X` and `Y`. No nondegenerate simplex of degree `m`
is required. A simplicial space is a contravariant functor from the
simplex category to topological spaces, with degree `n` indexed by the
ordinal `{0, …, n}`. Degeneracy is tested on the underlying simplicial
set: a simplex is degenerate if it comes from a lower degree along an
order-preserving surjection. The map `f` is a natural transformation.

Call `f` proper if its component `f_n : X_n → Y_n` is proper for every
`n ≥ 0`. Is this equivalent to properness of the induced map `|f|` on
geometric realizations? The statement below asserts the equivalence.
Here proper means continuous and closed with compact fibers
(`IsProperMap`), with no separation hypotheses on the spaces.

The realization has the quotient topology from the disjoint union of
the products `X_n × Δⁿ`, where `Δⁿ` is the standard topological simplex.
For each order-preserving map `θ : [a] ⟶ [b]`, the quotient identifies
`(X(θ)(x), t)` in degree `a` with `(x, θ_* t)` in degree `b`, where
`θ_*` is the affine map on simplices induced by `θ`. The induced map
sends the class of `(x, t)` in degree `n` to that of `(f_n(x), t)`.

The source motivates the dimension bound by considering a simplicial
set with finitely many but at least one nondegenerate simplex in every
degree, viewed as a simplicial space with discrete levels. Its map to
a point is proper in every degree, but its realization is not compact.
-/

namespace OMA.S_mo_19232

open CategoryTheory

abbrev RealizationPieces (X : SimplicialObject TopCat) :=
  Σ n : SimplexCategory,
    (X.obj (Opposite.op n) : Type _) × (SimplexCategory.toTop₀.obj n : Type)

def realizationRel (X : SimplicialObject TopCat) (p q : RealizationPieces X) : Prop :=
  ∃ (a b : SimplexCategory) (θ : a ⟶ b)
    (x : X.obj (Opposite.op b)) (t : SimplexCategory.toTop₀.obj a),
    p = ⟨a, ((X.map θ.op).hom x, t)⟩ ∧
    q = ⟨b, (x, (SimplexCategory.toTop₀.map θ).hom t)⟩

abbrev Realization (X : SimplicialObject TopCat) :=
  Quot (realizationRel X)

noncomputable def realizationMap {X Y : SimplicialObject TopCat} (f : X ⟶ Y) :
    Realization X → Realization Y :=
  Quot.map
    (fun p : RealizationPieces X =>
      (⟨p.1, ((f.app (Opposite.op p.1)).hom p.2.1, p.2.2)⟩ : RealizationPieces Y))
    (by
      intro p q h
      unfold realizationRel at h ⊢
      rcases h with ⟨a, b, θ, x, t, rfl, rfl⟩
      refine ⟨a, b, θ, (f.app (Opposite.op b)).hom x, t, ?_, rfl⟩
      exact congrArg
        (fun g : X.obj (Opposite.op b) ⟶ Y.obj (Opposite.op a) =>
          (⟨a, (g.hom x, t)⟩ : RealizationPieces Y))
        (f.naturality θ.op))

theorem main : ∀ (m : ℕ) (X Y : SimplicialObject TopCat) (f : X ⟶ Y),
    SSet.HasDimensionLT (X ⋙ forget TopCat) (m + 1) →
    SSet.HasDimensionLT (Y ⋙ forget TopCat) (m + 1) →
    ((∀ n : ℕ, IsProperMap (⇑((f.app (Opposite.op (SimplexCategory.mk n))).hom))) ↔
      IsProperMap (realizationMap f)) := by
  sorry

end OMA.S_mo_19232
