import Mathlib

/-!
# Tate cohomology for group algebras

Source: https://mathoverflow.net/questions/346025 (Mare, 14 November 2019)
Credit: @sobrien032

> Question: Do we have $dim(T^i(M,M)) \geq dim(Ext_A^1(M,M))$?

`main` states the affirmative answer for every finite group, field, module and degree
in the conventions below.

* `M : Rep k G` is a left module over the group algebra `A = k[G]`, via
  `Rep.equivalenceModuleMonoidAlgebra`. The field, group and representation use
  Lean's base universe `Type`. The module is finite-dimensional over `k`, the customary
  module category in the question's representation-finite context. All
  dimensions are over `k`.
* `tateCohomology ((Rep.ihom M).obj M) i` uses the standard identification
  of `T^i(M,M)` with the Tate cohomology of `G` with coefficients in
  `End_k(M)`, on which `g` acts by `f ↦ ρ(g) ∘ f ∘ ρ(g⁻¹)`.
  Tensoring a complete projective resolution of the trivial module with `M`
  gives a complete projective resolution of `M`. Tensor-Hom adjunction
  identifies the cohomology with the stable maps `Ω^i(M) → M`, modulo maps
  factoring through projectives.
* The degree is any integer, as in Tate cohomology. The source uses `i ≥ 1`
  for the comparison of Tate cohomology with ordinary Ext.
  Mathlib's `Ext` in `Rep k G` supplies `Ext_A^1(M,M)`.
* The observation about representation-finite algebras is background to the
  question. The proposed inequality has no representation-type hypothesis.
-/

namespace OMA.S_mo_346025

open CategoryTheory

theorem main : ∀ (k G : Type) [Field k] [Group G] [Fintype G]
    (M : Rep.{0} k G) [FiniteDimensional k M] (i : ℤ),
    Module.finrank k (((Ext k (Rep.{0} k G) 1).obj (Opposite.op M)).obj M) ≤
      Module.finrank k (tateCohomology ((Rep.ihom M).obj M) i) := by
  sorry

end OMA.S_mo_346025
