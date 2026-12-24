import Mathlib

/-!
Source: https://mathoverflow.net/questions/333068
Credit: @Kay0k1

One boundary label, finite state sum with a common first-order q-shift ratio up to state-dependent constant factors. For two sectors derive an explicit second-order recurrence without division, including vanishing ratios. No claim that general 6j sums satisfy this ansatz.
-/

namespace OMA.S_mo_333068

theorem main :
  ∀ (q a b : ℂ) (r f g : ℕ → ℂ),
    (∀ n, f (n+1) = a * r n * f n) → (∀ n, g (n+1) = b * r n * g n) →
    (∀ n, r n = 1 - q^n) → ∀ n : ℕ,
    f (n+2) + g (n+2) - (a+b)*(1-q^(n+1))*(f (n+1)+g (n+1)) +
      a*b*(1-q^(n+1))*(1-q^n)*(f n+g n) = 0 := by
  sorry

end OMA.S_mo_333068
