import Mathlib

/-!
# Legendre's conjecture for polynomials over a finite field

Source: https://arxiv.org/abs/1302.0625
Credit: @SkylerIreland

Let `q` be an odd prime power and `m ≥ 1`. Show that for every monic `g ∈ 𝔽_q[t]` of degree `m`
there is `r ∈ 𝔽_q[t]` with `r = 0` or `deg r ≤ m - 1` such that `g² + r` is irreducible.
Equivalently, every block of the `q^m` monic polynomials of degree `2m` sharing their top `m`
coefficients (the polynomials between two consecutive squares) contains an irreducible
polynomial: the `𝔽_q[t]` analogue of Legendre's conjecture on a prime between `n²` and `(n+1)²`.
The restriction to odd `q` is needed: for `q` even, `t² + c` is a square for every `c ∈ 𝔽_q`.
Known for each fixed degree once `q` is large (Bank, Bary-Soroker and Rosenzweig, 2015).

`𝔽_q` ranges over all finite fields of odd cardinality (any two of the same cardinality are
isomorphic). The condition `r = 0 ∨ deg r ≤ m - 1` is `r.degree < m`, as `degree 0 = ⊥`.
-/

namespace OMA.S_legendre_conjecture_polynomials_over_finite_fields

open Polynomial

theorem main : ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ m : ℕ, 1 ≤ m → ∀ g : K[X], g.Monic → g.natDegree = m →
      ∃ r : K[X], r.degree < m ∧ Irreducible (g ^ 2 + r) := by
  sorry

end OMA.S_legendre_conjecture_polynomials_over_finite_fields
