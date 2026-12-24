import Mathlib

/-!
# Is this a quasi-crystal and/or a fractal?

Source: https://mathoverflow.net/questions/254252
Credit: @yhay81

The question discusses aperiodic order and quasicrystals, and the final comment
on the question recalls the crystallographic restriction theorem: a periodic
lattice in the plane cannot have an axis of `n`-fold rotational symmetry for
`n = 5` or `n > 6` (the only allowed orders are `1, 2, 3, 4, 6`).

This statement formalizes the 2-dimensional crystallographic restriction
theorem: for any orientation-preserving integer lattice automorphism
`A : Matrix (Fin 2) (Fin 2) ℤ` with `A.det = 1`, if `A` has finite order `n`
(i.e. `0 < n`, `A ^ n = 1`, and `∀ k, 0 < k → k < n → A ^ k ≠ 1`), then
`n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6` (in particular, `n ≠ 5` and `n ≤ 6`).

Not stated here: higher-dimensional generalizations, the cut-and-project
Fibonacci tiling, Fourier diffraction spectra, or classification of the
image in the question.
-/

namespace OMA.S_mo_254252

theorem main :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ),
      A.det = 1 →
      0 < n →
      A ^ n = 1 →
      (∀ k : ℕ, 0 < k → k < n → A ^ k ≠ 1) →
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  sorry

end OMA.S_mo_254252
