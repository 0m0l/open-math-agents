import Mathlib

/-!
Source: https://mathoverflow.net/questions/224945

The question asks, in particular, for a counterexample to positivity
when the nonnegative elliptic symbol vanishes at only one frequency.
The statement gives such a counterexample in one spatial dimension.
The symbol is p(x, ξ) = a(x) ξ² with a at least one and a minus one
smooth of compact support. Thus all coefficient derivatives are
bounded, the order-two symbol is uniformly elliptic at high frequency,
and its zero set is exactly the single frequency ξ = 0 at every x.

The Weyl operator on this quadratic symbol is written in its
differential form: minus h² times a u'' + a' u' + a'' u / 4.
The conclusion exhibits a real smooth compactly supported test
function with strictly negative quadratic form for every h > 0.
This also obstructs the corresponding assertion for matrix symbols
by taking a scalar multiple of the identity.

The MathOverflow reply discusses Wick quantization and gives no
counterexample for Weyl quantization here.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_224945

open MeasureTheory Set

def symbol (a : ℝ → ℝ) (x ξ : ℝ) : ℝ := a x * ξ ^ 2

noncomputable def weylQuadratic (h : ℝ) (a u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(h ^ 2) * (a x * deriv (deriv u) x + deriv a x * deriv u x +
    deriv (deriv a) x * u x / 4)

theorem main :
    ∃ a : ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) a ∧ HasCompactSupport (fun x => a x - 1) ∧
      (∀ k : ℕ, BddAbove (range fun x => |iteratedDeriv k a x|)) ∧
      (∀ x ξ, 0 ≤ symbol a x ξ ∧ (symbol a x ξ = 0 ↔ ξ = 0)) ∧
      (∀ x ξ, 1 ≤ |ξ| → (1 + ξ ^ 2) / 2 ≤ symbol a x ξ) ∧
      ∀ h : ℝ, 0 < h → ∃ u : ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) u ∧ HasCompactSupport u ∧
        (∫ x, u x * weylQuadratic h a u x) < 0 := by
  sorry

end OMA.S_mo_224945
