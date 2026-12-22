import OMAStatements.S_oeis_a259484

/-!
# Reduction of OEIS A259484

For odd, non-perfect-power `n` the target asserts three independent facts:

1. `populated n` — some positivity/nonemptiness property holds at `n`.
2. `populated (n - 1) → a n < a (n - 1)` — **if** the property holds at `n - 1` then `a n` is strictly smaller than its
   predecessor (a *left* local-minimum statement).
3. `populated (n + 1) → a n < a (n + 1)` — likewise against the successor (a *right* local-minimum statement).

These are independent: (1) is an unconditional property of `n`, while (2) and (3) are conditional comparisons against
different neighbours. Neither neighbour comparison implies the other — `a` could dip below its predecessor yet rise
above its successor — and neither follows from populatedness at `n`. So the conjunction splits into one unconditional
claim plus two one-sided local-minimum claims, each attackable separately; `main` regroups them.
-/

namespace OMA.R_oeis_a259484_R1

open OMA.S_oeis_a259484

/-- The property holds at `n`. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ¬ isPerfectPower n → populated n

/-- `a n` is below its predecessor when that neighbour is populated. -/
def H2 : Prop := ∀ n : ℕ, Odd n → ¬ isPerfectPower n → (populated (n - 1) → a n < a (n - 1))

/-- `a n` is below its successor when that neighbour is populated. -/
def H3 : Prop := ∀ n : ℕ, Odd n → ¬ isPerfectPower n → (populated (n + 1) → a n < a (n + 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a259484.main := by
  intro h1 h2 h3 n ho hn
  exact ⟨h1 n ho hn, h2 n ho hn, h3 n ho hn⟩

end OMA.R_oeis_a259484_R1
