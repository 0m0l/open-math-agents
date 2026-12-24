import Mathlib

/-!
# Every plane conic over `𝔽_p` has an `𝔽_p`-rational point

Source: https://mathoverflow.net/questions/325014, comment by Ariyan Javanpeykar. For a smooth
proper geometrically connected scheme `X → Spec ℤ` whose fibres are curves of genus zero, the
comment notes that `X(𝔽_p)` is non-empty for every prime `p`, provable by Hasse-Weil "or a more
direct argument à la Chevalley-Warning", and then concludes via Hasse-Minkowski that
`X ≅ ℙ¹`. The fibres are plane conics, so the point-counting step is the statement that every
conic in `ℙ²(𝔽_p)` has an `𝔽_p`-point. That statement is formalized here: for every prime `p`
and every ternary quadratic form
`a x² + b y² + c z² + d x y + e x z + f y z` over `ZMod p` (degenerate forms and the zero form
included) there is a nonzero `(x, y, z)` on which the form vanishes.

Credit: @yhay81

Not stated here: the identification of the fibres of `X` with plane conics, the lifting to
`ℤ_p`-points, the Hasse-Minkowski step, and the question's conclusion `X ≅ ℙ¹_ℤ`.
-/

namespace OMA.S_mo_325014

/-- Every ternary quadratic form over `𝔽_p` has a nontrivial zero. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (a b c d e f : ZMod p),
      ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * x * y + e * x * z + f * y * z = 0 := by
  sorry

end OMA.S_mo_325014
