import Mathlib

/-!
# Continuous maps S^2 → R^2 with two-dimensional image whose n-point sets contain no disc
Source: https://mathoverflow.net/questions/353484

For a map `f : X → Y` the asker calls the `n`-point set the set of `p ∈ Y` whose preimage
`f⁻¹{p}` has exactly `n` points. For continuous `f : S^2 → R^2` whose image is two-dimensional,
the asker's intuition is that the odd-point sets are one-dimensional (loops) and that for at least
one even `e` the `e`-point set is two-dimensional, with discs as connected components. They ask
for rigorous statements about this case.

Answer: for merely continuous maps this intuition fails. There is a continuous
`f : S^2 → R^2` whose image has nonempty interior (so it is two-dimensional), but for every
`n ≥ 1` the `n`-point set has empty interior; in particular no `n`-point set contains a disc.
Construction: `f(x, y, z) = (c(x), c(y))`, where `c` is a continuous nondecreasing
devil's-staircase type function that is constant on a dense family of intervals and not
constant on `[-1/2, 1/2]`. Near every point of the image there are points whose preimage
contains a whole arc, so points with finitely many preimages cannot fill an open set.
Hence any rigorous version of the intuition needs extra hypotheses on `f` (for example
smoothness, finite fibres, or genericity).
-/

namespace OMA.S_mo_353484

theorem main : ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ × ℝ,
    Continuous f ∧ (interior (Set.range f)).Nonempty ∧
      ∀ n : ℕ, 0 < n → interior {p : ℝ × ℝ | (f ⁻¹' {p}).encard = n} = ∅ := by
  sorry

end OMA.S_mo_353484
