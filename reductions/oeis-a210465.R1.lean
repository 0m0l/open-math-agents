import OMAStatements.S_oeis_a210465

/-!
# Reduction of OEIS A210465

The target describes the **gaps** between consecutive primes around the sequence, in four independent claims:

1. `∀ n ≥ 2, nextPrime (a n) = a n + 4 ∨ nextPrime (a n) = a n + 6` — the next prime is always at distance **`4` or `6`**
   (a dichotomy on the gap).
2. `Set.Infinite {n | 2 ≤ n ∧ nextPrime (a n) = a n + 4}` — the gap `4` occurs **infinitely often**.
3. `Set.Infinite {n | 2 ≤ n ∧ nextPrime (a n) = a n + 6}` — the gap `6` also occurs **infinitely often**.
4. `∀ n ≥ 2, nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime` — whenever the gap is `4`, adding `2` again gives a
   prime (so the three primes form a **prime triplet**).

These are independent: (1) is a dichotomy, (2) and (3) are infinitude statements about the two branches of that dichotomy
(which are mutually exclusive index sets, so neither implies the other), and (4) is a structural consequence only on the
gap-`4` branch. Splitting gives four separately attackable claims; `main` regroups them.
-/

namespace OMA.R_oeis_a210465_R1

open OMA.S_oeis_a210465

/-- The next prime is at distance `4` or `6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → nextPrime (a n) = a n + 4 ∨ nextPrime (a n) = a n + 6

/-- The gap `4` occurs infinitely often. -/
def H2 : Prop := Set.Infinite {n : ℕ | 2 ≤ n ∧ nextPrime (a n) = a n + 4}

/-- The gap `6` occurs infinitely often. -/
def H3 : Prop := Set.Infinite {n : ℕ | 2 ≤ n ∧ nextPrime (a n) = a n + 6}

/-- On the gap-`4` branch, the three primes form a triplet. -/
def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a210465.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a210465_R1
