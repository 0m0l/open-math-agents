import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_245071

/-- Ordered-pair quadratic extension `K[i] = K × K` of a field `K` (MathOverflow 245071,
analogous to constructing the algebraic closure `ACF = CF[i]` of Conway's real closed field
`CF` of surreal numbers as ordered pairs). -/
structure PairExt (K : Type*) where
  re : K
  im : K

/--
Quadratic pair construction `K[i]` over any linearly ordered field `K`
(MathOverflow 245071, comment on representing `ACF = CF[i]` as ordered pairs):
For any linearly ordered field `K`:
1. `PairExt K` carries a field structure with `(a, b) + (c, d) = (a + c, b + d)` and
   `(a, b) * (c, d) = (a * c - b * d, a * d + b * c)`, into which `K` embeds via `a ↦ (a, 0)`
   with `⟨0, 1⟩ ^ 2 = -1`.
2. Moreover, if every nonnegative element of `K` has a square root (as in Conway's real closed
   field of surreal numbers or `ℝ`), then every element of `PairExt K` has a square root.
-/
theorem main :
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∃ (_ : Field (PairExt K)),
        (∀ z w : PairExt K,
          z + w = ⟨z.re + w.re, z.im + w.im⟩ ∧
          z * w = ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩) ∧
        (⟨0, 1⟩ : PairExt K) * ⟨0, 1⟩ = -1 ∧
        ((∀ t : K, 0 ≤ t → ∃ s : K, s * s = t) →
          ∀ z : PairExt K, ∃ w : PairExt K, w * w = z) := by
  sorry

end OMA.S_mo_245071
