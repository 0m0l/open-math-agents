import Mathlib

/-!
# Periodicity of density of laminated lattices
Source: https://mathoverflow.net/questions/294411

QUESTION (in the post's words): let `λ_n` be the determinant of the laminated lattice `Λ_n` in
`R^n` (all distances `≥ 2`, maximal density among lattices containing a laminated lattice of one
dimension less; so `λ_n = (covolume Λ_n)^2` is the Gram determinant, `λ_0 = λ_24 = 1` for the
one-point lattice and the Leech lattice).  Conway and Sloane prove `λ_{24+n} = 2^{-n} λ_n` and
`λ_{24-n} = λ_n` for `0 ≤ n ≤ 24`.  The asker ends: "Does the first identity generalise to all
`n ∈ N`?"

ANSWER: **No.**  Every lattice in `R^m` whose nonzero vectors all have length `≥ 2` has covolume at
least the volume `V_m = π^(m/2)/Γ(m/2+1)` of the unit ball (the unit balls around its points are
disjoint, so the packing density `V_m/covol` is at most `1`), i.e. Gram determinant at least `V_m^2`.
If the identity held for all `n`, then iterating it with `n = 0, 24, 48, …, 192` gives
  `λ_{24k} = 2^{-12k(k-1)}`,  hence  `λ_216 = 2^{-864}`,
so the covolume of `Λ_216` would be `2^{-432}`; but
  `V_216 = π^108/108! > 2^{-400.06} > 2^{-432}`.
So `λ_216` cannot take the forced value as the Gram determinant of a lattice of minimal distance
`2`. The identity must fail at one of `n = 0, 24, …, 192`. In this iteration over multiples of 24,
dimension 216 is the first to conflict with the packing bound.

HOW THE LEAN STATEMENT ENCODES IT: the theorem says there are no `lam : N → R` and `Z`-bases `b n` of
`R^(n+24)` such that `lam 0 = 1`, `lam (n+24)` is the Gram determinant of the lattice spanned by
`b n` (the square of the covolume, i.e. of the volume of a fundamental domain), all nonzero vectors
of every one of these lattices have length `≥ 2`, and `lam (n+24) = lam n / 2^n` for all `n`.  The
asker's `λ` is exactly such a `lam`: `λ_0 = 1`, and each `λ_{n+24}` is the Gram determinant of the
laminated lattice `Λ_{n+24}`, whose nonzero vectors have length `≥ 2`.  Hence the theorem is the
negation of the generalisation the asker asks about.  It is stronger than necessary: it does not use
that the lattices are laminated, nor that they are densest.

The page has no answers, and we found no reference for this observation; it is an elementary
consequence of the packing bound (Minkowski), not of any classification of laminated lattices.

The post also claims that the identity is equivalent to 24-periodicity of
`f n = log2 λ_n + n(24-n)/96`.  That reformulation has an arithmetic slip: under the identity,
`f (24+n) = f n - 3n/2`, and the normalisation for which the identity is equivalent to
24-periodicity is `log2 λ_n - n(24-n)/48`.  This does not affect the answer above.
-/

namespace OMA.S_mo_294411

open MeasureTheory Module

theorem main :
    ∀ (lam : ℕ → ℝ)
      (b : (n : ℕ) → Basis (Fin (n + 24)) ℝ (EuclideanSpace ℝ (Fin (n + 24)))),
      lam 0 = 1 →
      (∀ n, lam (n + 24) = (volume (ZSpan.fundamentalDomain (b n))).toReal ^ 2) →
      (∀ n, ∀ v ∈ Submodule.span ℤ (Set.range (b n)), v ≠ 0 → 2 ≤ ‖v‖) →
      ¬ ∀ n, lam (n + 24) = lam n / 2 ^ n := by
  sorry

end OMA.S_mo_294411
