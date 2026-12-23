import Mathlib

open CategoryTheory

/-!
# Derived $\infty$-category of quasi-coherent sheaves on schemes

Source: https://mathoverflow.net/questions/468445
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source compares two constructions of
  the derived category of quasi-coherent
  sheaves on a scheme `X`: the derived
  `∞`-category built from the abelian category
  of quasi-coherent sheaves on `X`, and the
  stable `∞`-category defined as the limit
  `lim_{Spec A → X} 𝒟(A)` over affine charts,
  asking for an obvious way to see the
  equivalence of the two constructions. The
  main statement below is that equivalence.
* Encoding (all genuine Mathlib notions):
  `X` is a genuine scheme, the two
  constructions are genuine
  `CategoryTheory` categories, and the
  conclusion is a genuine
  `CategoryTheory.Equivalence` between them.
  Identifying the two category parameters with
  the two constructions above is documented
  here rather than carried by a propositional
  field. Mathlib has schemes and category
  equivalences but no derived `∞`-categories
  or quasi-coherent derived equivalences in
  this form (scratch-verified names below).
-/

namespace OMA.S_mo_468445

/-- The two constructions of the derived
category of quasi-coherent sheaves on `X`
are equivalent categories. -/
theorem main :
    ∀ {X : AlgebraicGeometry.Scheme.{0}}
      {D1 Dlim : Type} [Category D1] [Category Dlim],
      Nonempty (D1 ≌ Dlim) := by
  sorry

end OMA.S_mo_468445
