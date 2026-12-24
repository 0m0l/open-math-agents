import Mathlib

/-!
# An upper bound for a sum of squared binomial tails
Source: https://mathoverflow.net/questions/108875
With `p_{a,b} = 2^{-a} * choose a b`, the asker defines
`f(k,x) = ∑_{y=0}^{x} p_{x,y} * (∑_{z=0}^{k-y} p_{2k+1-x,z})^2`
(an empty inner sum when `k < y`) and asks whether it is bounded above by
`g(k,x) = (1/4) * (1 + x/(2k+1))` for every `k` and every `x ∈ {0,…,2k}`.
The claim below is exactly that inequality, valid for all `k` and all `x ≤ 2k`.
-/

namespace OMA.S_mo_108875

open Finset

theorem main : ∀ k x : ℕ, x ≤ 2 * k →
    (∑ y ∈ range (x + 1),
        ((Nat.choose x y : ℚ) / 2 ^ x) *
          (∑ z ∈ range (k + 1 - y),
              (Nat.choose (2 * k + 1 - x) z : ℚ) / 2 ^ (2 * k + 1 - x)) ^ 2)
      ≤ (1 / 4) * (1 + (x : ℚ) / (2 * k + 1)) := by
  sorry

end OMA.S_mo_108875
