import Mathlib

/-!
# Finite dimensionality of Galois cohomology

Source: https://mathoverflow.net/questions/469884
Credit: @TeranUpchurch

Question (MathOverflow 469884): Let `G_S` be the maximal extension of `Q`
unramified outside a finite set of primes `S`, with Galois group `G_S`. It is
known that for every finitely generated `G_S`-module `M` over `Q_p`, the Galois
cohomology groups `H^i(G_S, M)` are finite-dimensional over `Q_p`. The question
asks whether finite-dimensionality persists for arbitrary discrete `G_S`
modules, and in particular whether `H^i(G_S, M)` is finite-dimensional for
every finite `G_S`-module `M` over `Q_p`. The page has no answers; an expert
comment states that finiteness holds for any profinite group satisfying
condition (Fin `p`), citing Proposition 2.1 of Conrad-Diamond-Taylor and
Appendix B of Rubin's Euler Systems.

Mathematical formulation and reading choices (all built directly from Mathlib):
* Mathlib has no absolute Galois groups `G_S`, no profinite group cohomology
  with continuity conditions, and no `Q_p`-arithmetic Galois modules. The
  statement below is the finite-level content of the asserted finiteness:
  finite groups satisfy condition (Fin `p`) trivially, and for them every
  group cohomology group with finite-dimensional coefficients is finite.
* Precisely: let `k` be a field, `G` a finite group, and `A` a
  finite-dimensional `k`-linear representation of `G` (Mathlib `Rep k G`).
  Then `main` asserts that for every degree `n`, the `n`-th group cohomology
  `groupCohomology A n` (Mathlib, cohomology of the inhomogeneous cochain
  complex) is a finite `k`-module. Taking `k = Q_p` gives the coefficient
  field of the question; all degrees `n` are retained.
* The profinite group `G_S`, the condition (Fin `p`), and arbitrary discrete
  `G_S`-modules are not formalized; nothing about them is claimed. Degenerate
  checks: the trivial group and the zero representation give zero cohomology,
  and e.g. `C_2` with the sign representation over `Q_2` has nonzero odd-degree
  cohomology, so the assertion is non-vacuous over finite groups.
-/

namespace OMA.S_mo_469884

open CategoryTheory

/-- MathOverflow 469884 (finite-level finiteness asserted in the expert comment
on the page): for a finite group `G` and a finite-dimensional representation
`A` over a field `k`, every group cohomology group `H^n(G, A)` is finite over
`k`. -/
theorem main :
    ∀ (k : Type) [Field k] (G : Type) [Group G] [Finite G]
      (A : Rep k G) [FiniteDimensional k A] (n : ℕ),
      Module.Finite k (groupCohomology A n) := by
  sorry

end OMA.S_mo_469884
