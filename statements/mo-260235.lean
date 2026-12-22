import Mathlib

/-!
# Elementary proof that a Möbius sum tends to 1

Source: https://mathoverflow.net/questions/260235 (question asked by H A Helfgott)
Credit: @EHRobinson

Let `F(x) = ∑_{d ≤ x} μ(d)/d · log(x/d)`. The asker wants an elementary proof that
`F(x) = 1 + o(1)` as `x → ∞`.

Claim stated: `F(x) → 1` as `x → ∞` (real `x`), where the sum runs over the positive integers
`d ≤ x`, `μ` is the Möbius function, and `log(x/d) ≥ 0` there, so no junk values of `Real.log`
occur.

Not stated here: the request for an elementary proof (using `ζ(s)` only for `Re(s) ≥ 1`), the
hoped-for rate `1 + O(1/log x)`, and explicit bounds.
-/

namespace OMA.S_mo_260235

theorem main :
    Filter.Tendsto
      (fun x : ℝ => ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) * Real.log (x / (d : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_260235
