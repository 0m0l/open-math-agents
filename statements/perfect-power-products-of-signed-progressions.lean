import Mathlib

/-!
# Perfect powers from products of consecutive terms of a coprime progression of integers of either sign

Source: https://arxiv.org/html/2611.33008v1#S1.Thmtheorem1
Credit: @nlhoahiep

Question, as the source states it: "Let k≥4 and ℓ≥2 be integers, and n,d,y nonzero integers with
d≥1 and gcd(n,d)=1. If n(n+d)(n+2d)⋯(n+(k−1)d)=y^ℓ, must one of the following hold?
(k,ℓ,n,d)=(4,3,−9,5) or (4,3,−6,5); 4∣k and (ℓ,n,d)=(2,1−k,2); k is an odd perfect square and
(ℓ,n,d)=(2,2−k,2)." (Conjecture 1.1 of K. Pratt.)

Conventions:
* `k, ℓ` are natural numbers; `n, d, y` are integers; the product is `∏_{i < k} (n + i d)`.

`main` states the conjecture (the answer "yes"). Its negation (a solution outside the list)
disproves it.
-/

namespace OMA.S_perfect_power_products_of_signed_progressions

open BigOperators

/-- The only perfect powers among products of `k ≥ 4` consecutive terms of a coprime progression
are the listed ones. -/
theorem main :
    ∀ (k ℓ : ℕ) (n d y : ℤ), 4 ≤ k → 2 ≤ ℓ → n ≠ 0 → y ≠ 0 → 1 ≤ d → Int.gcd n d = 1 →
      (∏ i ∈ Finset.range k, (n + i * d)) = y ^ ℓ →
        (k = 4 ∧ ℓ = 3 ∧ n = -9 ∧ d = 5) ∨ (k = 4 ∧ ℓ = 3 ∧ n = -6 ∧ d = 5) ∨
        (4 ∣ k ∧ ℓ = 2 ∧ n = 1 - k ∧ d = 2) ∨
        (Odd k ∧ IsSquare k ∧ ℓ = 2 ∧ n = 2 - k ∧ d = 2) := by
  sorry

end OMA.S_perfect_power_products_of_signed_progressions
