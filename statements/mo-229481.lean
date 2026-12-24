import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int

/-!
# No ample smooth rational curve class on `ℙ²` blown up at `k ≥ 2` points

Source: https://mathoverflow.net/questions/229481, the only answer (Will Sawin). For `X` the
blow-up of `ℙ²` at `k ≥ 2` points, with hyperplane class `H` and exceptional curves `Eᵢ`, take
`D = nH − ∑ mᵢEᵢ`. Then `D·D = n² − ∑ mᵢ²` and `D·K = −3n + ∑ mᵢ`; ampleness gives `mᵢ ≥ 1`
(intersection with `Eᵢ`) and `n − ∑ mᵢ − 1 > 0` (intersection with the line through the points),
and the answer shows that these force `D·D + D·K ≠ −2`, so no ample class is the class of a smooth
rational curve (adjunction); hence such `X` has no very ample smooth rational curve.

Stated here: the arithmetic core of the answer: for every `k ≥ 2`, all integers `m₁, …, m_k ≥ 1`
and every integer `n` with `n − ∑ mᵢ − 1 > 0`, `n² − ∑ mᵢ² − 3n + ∑ mᵢ ≠ −2`.

Credit: @yhay81

Not stated here: the intersection theory of the blow-up and the adjunction formula (the
translation above), and the question's main ask (which varieties have a smooth very ample
hypersurface with surjective restriction on all cohomology).
-/

namespace OMA.S_mo_229481

theorem main : ∀ (k : ℕ), 2 ≤ k → ∀ (m : Fin k → ℤ), (∀ i, 1 ≤ m i) → ∀ n : ℤ,
    0 < n - ∑ i, m i - 1 → n ^ 2 - ∑ i, m i ^ 2 - 3 * n + ∑ i, m i ≠ -2 := by
  sorry

end OMA.S_mo_229481
