import Mathlib

/-!
# A closed form for the integral of (a^x - 1)(a^(1-x) - 1) / (x(1-x)) in terms of the exponential integral
Source: https://mathoverflow.net/questions/195585

The asker wants an expression for
  I(a, delta) = integral from delta to 1 of (a^x - 1)(a^(1-x) - 1) / (x (1 - x)) dx,  0 < delta < 1,
and believes it can be written with exponential integrals. This file states and (in the proof file)
proves such an expression, valid for every a > 0.

`Ein z` is the entire part of the exponential integral, given by its everywhere convergent series
  Ein z = sum_{k >= 0} (-1)^k z^(k+1) / ((k+1) (k+1)!)  ( = integral from 0 to z of (1 - e^(-t))/t dt ),
related to the usual exponential integral by Ei(x) = gamma + log |x| - Ein(-x) and E1(x) = -gamma - log x + Ein(x).
Since `Ein` is defined (and finite) for all real arguments, the negative arguments that trouble the asker
cause no difficulty. With L = log a and F(T) = Ein(-L T) + a Ein(L T), the claim is
  I(a, delta) = F(1) - F(delta) + F(1 - delta).
-/

namespace OMA.S_mo_195585

/-- The entire function `Ein z = ∑_{k ≥ 0} (-1)^k z^(k+1) / ((k+1) (k+1)!)`. -/
noncomputable def Ein (z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * z ^ (k + 1) / (((k : ℝ) + 1) * ((k + 1).factorial : ℝ))

theorem main : ∀ a δ : ℝ, 0 < a → 0 < δ → δ < 1 →
    ∫ x in δ..1, (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x)) =
      (Ein (-(Real.log a) * 1) + a * Ein (Real.log a * 1))
      - (Ein (-(Real.log a) * δ) + a * Ein (Real.log a * δ))
      + (Ein (-(Real.log a) * (1 - δ)) + a * Ein (Real.log a * (1 - δ))) := by
  sorry

end OMA.S_mo_195585
