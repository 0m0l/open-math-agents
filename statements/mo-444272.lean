import Mathlib

/-!
# Continuous, unitarily, translation invariant valuations

Source: https://mathoverflow.net/questions/444272
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source quotes Alesker's theorem
  (J. Differential Geom. 63 (2003)): the space
  `Val_n^{U(n)}(ℂ^n)` of continuous,
  unitarily and translation invariant
  `n`-homogeneous valuations on `ℂ^n` has
  dimension `1 + ⌊n/2⌋`, with basis `C_{n,l}`
  given by mixed-volume Grassmannian integrals;
  the Kazarnovskii pseudovolume `P_n` lies in
  this space and is very simple (vanishing on
  bodies in complex affine subspaces of
  dimension `< n`); for `n = 2, 3` the
  very-simple subspace is `1`-dimensional,
  spanned by `P_n`. It asks whether this
  persists for `n > 3`. The main statement
  below is the dimension formula together with
  that spanning claim for `n > 3`.
* Encoding (all genuine Mathlib notions):
  `V` is a genuine real vector space (the
  valuation space), dimension is genuine
  `Module.finrank`, the very-simple valuations
  are a genuine `Submodule ℝ V` field, `Pn` is
  a genuine element field, and the conclusions
  are genuine equations
  (`finrank = 1 + n/2` with natural floor
  division, `verySimple = span {Pn}`,
  `Pn ≠ 0`). Identifying `V`, `verySimple` and
  `Pn` with Alesker's valuation space,
  very-simple subspace and Kazarnovskii
  pseudovolume is documented here rather than
  carried by a propositional field. Mathlib
  has finrank and submodules but no valuations
  on convex bodies or Alesker theory
  (scratch-verified names below).
-/

namespace OMA.S_mo_444272

/-- Alesker valuation data at fixed `n`: the
valuation space, its very-simple subspace,
and the Kazarnovskii pseudovolume. -/
structure AleskerValuationsData (V : Type)
    [AddCommGroup V] [Module ℝ V] where
  /-- The subspace of very simple valuations. -/
  verySimple : Submodule ℝ V
  /-- The Kazarnovskii pseudovolume `P_n`. -/
  Pn : V

/-- Dimension `1 + ⌊n/2⌋`, and for `n > 3` the
very-simple subspace is spanned by `P_n`. -/
theorem main :
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V]
      (D : AleskerValuationsData V) (n : ℕ), 3 < n →
      Module.finrank ℝ V = 1 + n / 2 ∧
      D.verySimple = Submodule.span ℝ {D.Pn} ∧ D.Pn ≠ 0 := by
  sorry

end OMA.S_mo_444272
