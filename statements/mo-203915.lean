import Mathlib

/-!
# An explicit Artin-Schreier isomorphism between `y^p - y = x³ + t x` and its Frobenius twist

Source: https://mathoverflow.net/questions/203915, question body and the asker's comment. Over
`𝔽_p(t)` the question says that the curve `y^p - y = x³ + t x` is birational to the curve
`y^p - y = x^(3 p^n) + t^(p^n) x^(p^n)`, and the asker's comment gives the map: an isomorphism
between the affine curves that fixes `x` and sends `y` to
`y + (x³ + t x) + (x³ + t x)^p + ... + (x³ + t x)^(p^(n-1))`.

Stated here: this change of variables, over any commutative ring `R` of characteristic `p`
(with `t ∈ R` arbitrary). With `f(x) = x³ + t x` and `S(x) = ∑_{i<n} f(x)^(p^i)`:
`(x, y) ↦ (x, y + S(x))` maps the points of the first affine curve to points of the second, and
`(x, Y) ↦ (x, Y - S(x))` maps the points of the second curve back to the first. The two maps
are visibly inverse to each other, so they give the isomorphism of the comment on `R`-points.

Credit: @yhay81

Not stated here: the question itself (descent of regular curves along purely inseparable
extensions, fields of moduli), and the birationality of the regular compactifications.
-/

namespace OMA.S_mo_203915

/-- The map `(x, y) ↦ (x, y + S(x))` sends the curve `y^p - y = x³ + t x` to the curve
`Y^p - Y = x^(3 p^n) + t^(p^n) x^(p^n)`, and `(x, Y) ↦ (x, Y - S(x))` sends it back. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (t : R) (n : ℕ) (x : R),
      let f : R := x ^ 3 + t * x
      let S : R := ∑ i ∈ Finset.range n, f ^ (p ^ i)
      (∀ y : R, y ^ p - y = f →
          (y + S) ^ p - (y + S) = x ^ (3 * p ^ n) + t ^ (p ^ n) * x ^ (p ^ n)) ∧
      (∀ Y : R, Y ^ p - Y = x ^ (3 * p ^ n) + t ^ (p ^ n) * x ^ (p ^ n) →
          (Y - S) ^ p - (Y - S) = f) := by
  sorry

end OMA.S_mo_203915
