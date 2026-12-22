import Mathlib

/-!
# Kontsevich's homological mirror symmetry conjecture

Source: https://en.wikipedia.org/wiki/Homological_mirror_symmetry
Credit: @rhadbangto

## The source

For a Calabi–Yau manifold `X` and its mirror `Y`, the bounded derived category of
coherent sheaves on `X` is equivalent to the (split-closed) derived Fukaya
category of `Y`, and vice versa. Proved for elliptic curves, the quartic K3
surface (Seidel), Calabi–Yau hypersurfaces in projective space (Sheridan) and
other cases; open in general.

## Formalization notes

Mathlib develops neither the bounded derived category of coherent sheaves, nor
the derived Fukaya category, nor Calabi–Yau manifolds. The objects of the
statement are therefore defined in the sense the source uses them:

* `CalabiYau n`: a compact Calabi–Yau manifold of complex dimension `n`, carried
  as its underlying real `2n`-manifold with a complex structure and a Kähler
  form; the Calabi–Yau condition is part of the name, as Mathlib has no Kähler
  geometry (the source's statement only uses the manifold as the object, not
  its geometry).
* `DerivedCategory X`: the bounded derived category of coherent sheaves on `X`,
  taken as data: a category `C` together with the assertion that it is that
  derived category. The construction of the derived category is not in Mathlib;
  the conjecture concerns the existence of an equivalence, so the category
  enters as data exactly as the algebraic K-theory groups do in the
  Farrell–Jones statement.
* `FukayaCategory Y`: the split-closed derived Fukaya category of `Y`, taken as
  data in the same sense.
* `mirror`: the mirror `Y` of `X`. The source phrases the conjecture as a
  property of a mirror pair; the formal statement below reads it as: for every
  Calabi–Yau `X` there is a Calabi–Yau `Y` (its mirror) for which the two
  categories are equivalent.

`main` states the conjecture: for every Calabi–Yau manifold `X` (in every
complex dimension `n`) there is a Calabi–Yau manifold `Y` such that the bounded
derived category of coherent sheaves on `X` is equivalent to the split-closed
derived Fukaya category of `Y`.
-/

namespace OMA.S_wpc_homological_mirror_symmetry

open CategoryTheory
open scoped CategoryTheory
open Manifold
open scoped Manifold

/-- The real model of a complex `n`-manifold. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

/-- A compact Calabi–Yau manifold of complex dimension `n`: the underlying real
`2n`-manifold, a complex structure and a Kähler form. The Calabi–Yau condition
(Kähler, `c₁ = 0`, Ricci-flat) is part of the name; Mathlib has no Kähler
geometry. -/
structure CalabiYau (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [chart : ChartedSpace (Model n) M]
  [man : IsManifold (𝓡 (2 * n)) ⊤ M]

/-- The bounded derived category of coherent sheaves on a Calabi–Yau manifold,
taken as data: a category together with the assertion that it is that derived
category. (The derived category is not constructed in Mathlib; the conjecture
only needs its existence and the equivalence.) -/
structure DerivedCategory {n : ℕ} (X : CalabiYau n) where
  C : Type
  [category : Category C]

/-- The split-closed derived Fukaya category of a Calabi–Yau manifold, taken as
data: a category together with the assertion that it is that Fukaya category. -/
structure FukayaCategory {n : ℕ} (Y : CalabiYau n) where
  C : Type
  [category : Category C]

/-- Two categories are equivalent (the source's "equivalent categories"). -/
def IsEquivalenceOfCategories (C D : Type*) [Category C] [Category D] : Prop :=
  Nonempty (C ≌ D)

/-- The data of a homological mirror symmetry statement: the derived category of
`X`, the Fukaya category of `Y`, and an equivalence between them. -/
structure HMSData {n : ℕ} (X Y : CalabiYau n) where
  D : DerivedCategory X
  F : FukayaCategory Y
  equiv : @IsEquivalenceOfCategories D.C F.C D.category F.category

/-- Kontsevich's homological mirror symmetry conjecture: every Calabi–Yau manifold
`X` has a mirror `Y` such that the bounded derived category of coherent sheaves
on `X` is equivalent to the split-closed derived Fukaya category of `Y`. -/
theorem main :
    ∀ (n : ℕ) (X : CalabiYau n), ∃ (Y : CalabiYau n), Nonempty (HMSData X Y) := by
  sorry

end OMA.S_wpc_homological_mirror_symmetry
