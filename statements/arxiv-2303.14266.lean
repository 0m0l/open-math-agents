import Mathlib

/-!
# Binomial identity for the Chern limit of the Segre series

Arkadij Bojko and Jiahui Huang, *Equivariant Segre and Verlinde invariants for
Quot schemes*, the displayed identity in Section 4.2.1 following the Chern limit.
https://arxiv.org/abs/2303.14266

This identity combines the falling factorial and the generalized binomial
coefficient in the Chern limit computation. Upper entries are integers, so
the binomial coefficients also apply when the indicated exponent is negative.
-/

namespace OMA.S_arxiv_2303_14266

open Polynomial

theorem main : ∀ (n N k : ℕ) (r : ℤ), 0 < n → 0 < N → 0 < k → r ≠ 0 →
    (descPochhammer ℤ (k - 1)).smeval ((n : ℤ) * r - 1) *
        Ring.choose ((n : ℤ) * r - (k : ℤ)) (n * N - 1) =
      (descPochhammer ℤ (k - 1)).smeval ((n : ℤ) * (r - (N : ℤ))) *
        Ring.choose ((n : ℤ) * r - 1) (n * N - 1) := by
  sorry

end OMA.S_arxiv_2303_14266
