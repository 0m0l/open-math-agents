import Mathlib

/-!
# Wolstenholme's theorem in Glaisher's binomial form

Source: https://mathoverflow.net/questions/128433

The question quotes the second formulation of Wolstenholme's theorem,
`C(ap, bp) ≡ C(a, b) (mod p^3)`, credited to J. W. L. Glaisher, and asks which of Glaisher's
papers contains it; the comments point to his 1900 papers in the Quarterly Journal. We state
that congruence for every prime `p ≥ 5` and all natural numbers `a` and `b`. It fails for
`p = 3`, since `C(6, 3) = 20` is not `2` mod `27`.
-/

namespace OMA.S_mo_128433

theorem main : ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ a b : ℕ,
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 3] := by
  sorry

end OMA.S_mo_128433
