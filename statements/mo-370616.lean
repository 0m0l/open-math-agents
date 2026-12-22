import Mathlib.Algebra.Lie.OfAssociative

/-!
# The adjoint action of a Lie algebra on its cohomology in degrees `1` and `2` is trivial

Source: https://mathoverflow.net/questions/370616 (the answer).
Credit: @yhay81

The question computes `H^*(GL_n(ℤ_p); ℚ_p)` through Lazard's isomorphism with
`H^*(𝔤; ℚ_p)^G`. The answer's first claim is that `G` already acts trivially on `H^*(𝔤, ℚ_p)`:
"you can differentiate the action of `G` on `H^*(𝔤, ℚ_p)` and see that it vanishes", calling the
case of `H^1` a good exercise.

The differentiated action is the action of `x ∈ 𝔤` on cochains by
`(x • ω)(y₁, ..., y_d) = -∑ᵢ ω(y₁, ..., [x, yᵢ], ..., y_d)`. Stated here for any Lie algebra
`L` over a field `k`, with `k`-valued cochains:
1. on `H^1(L, k)`: a `1`-cocycle is a linear form `f` with `f([y, z]) = 0`, and `x • f` (the form
   `y ↦ -f([x, y])`) is zero;
2. on `H^2(L, k)`: for an alternating bilinear `2`-cocycle `ω` (`ω([y,z],w) + ω([z,w],y) +
   ω([w,y],z) = 0`) and any `x`, `x • ω` equals the coboundary of the `1`-cochain
   `ι_x ω = ω(x, ·)`, that is `(x • ω)(y, z) = -ω(x, [y, z])`; so `x` acts by zero on `H^2`.

Not stated here: higher degrees, Lazard's theorem, and the answer's second claim (the
computation of `H^*(𝔤)` for `𝔤𝔩_n` through `SU(n)`).
-/

namespace OMA.S_mo_370616

theorem main :
    ∀ (k L : Type) [Field k] [LieRing L] [LieAlgebra k L],
      (∀ f : L →ₗ[k] k, (∀ y z : L, f ⁅y, z⁆ = 0) → ∀ x y : L, -f ⁅x, y⁆ = 0) ∧
      (∀ ω : L →ₗ[k] L →ₗ[k] k, (∀ y : L, ω y y = 0) →
        (∀ y z w : L, ω ⁅y, z⁆ w + ω ⁅z, w⁆ y + ω ⁅w, y⁆ z = 0) →
          ∀ x y z : L, -ω ⁅x, y⁆ z - ω y ⁅x, z⁆ = -ω x ⁅y, z⁆) := by
  sorry

end OMA.S_mo_370616
