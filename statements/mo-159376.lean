import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic

/-!
# Degeneracy divisor of the "trace" morphism

Source: https://mathoverflow.net/questions/159376, comments on the question (scores 3 and 2).
For a finite morphism `f : X → Y` of smooth curves in characteristic `0`, the
degeneracy divisor of the trace pairing `f_* O_X → Hom(f_* O_X, O_Y)` equals `f_* R_f`. The
comments say this is a local claim and, in characteristic `0`, reduce it to the map
`x ↦ x^n` (the score-2 comment: one checks that both conditions occur exactly when `n > 1`). For
`x ↦ x^n` the divisor `f_* R_f` is `n - 1` times the branch point (ramification index `e = n`).
Credit: @yhay81

This file states that local computation. Conventions: `k` is a field of characteristic `0`,
the base is `R = k[y]` (`Polynomial k`, with `y = Polynomial.X`), and the cover is
`A = R[x]/(x^n - y)` (`AdjoinRoot (X ^ n - C y)`), a free `R`-module with basis
`1, x, ..., x^(n-1)`. The Gram matrix of the trace pairing `(a, b) ↦ Tr_{A/R}(a b)` in this
basis is `Algebra.traceMatrix R (fun i => x ^ i)`. Its determinant is `± n^n y^(n-1)`, so the
degeneracy divisor of the trace pairing is `n - 1` times the point `y = 0`, and it is
nonzero exactly when `n > 1`.

Not stated here: the global claim for arbitrary finite morphisms of smooth curves, the
reduction to the completed local rings (étale base change), and the characteristic `p` case.
-/

namespace OMA.S_mo_159376

open Polynomial

/-- In characteristic `0`, for `n ≥ 1`, the determinant of the trace form of
`k[y][x]/(x^n - y)` over `k[y]` in the basis `x^i` (`i < n`) is `u y^(n-1)` with
`u = ± n^n ≠ 0`. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ), 1 ≤ n →
      ∃ u : k, (u = (n : k) ^ n ∨ u = -(n : k) ^ n) ∧ u ≠ 0 ∧
        (Algebra.traceMatrix (Polynomial k)
          (fun i : Fin n => (AdjoinRoot.root (X ^ n - C X : Polynomial (Polynomial k))) ^ (i : ℕ))).det =
            C u * X ^ (n - 1) := by
  sorry

end OMA.S_mo_159376
