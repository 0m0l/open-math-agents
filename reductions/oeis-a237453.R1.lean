import OMAStatements.S_oeis_a237453

/-!
# Reduction of OEIS A237453

The target makes three independent claims about the sequence:

1. `∀ n > 4, 0 < a n` — every sufficiently late term is **positive**.
2. `∀ n > 144, a n ≠ 1` — no sufficiently late term **equals `1`**.
3. `∀ n > 0, ∃ p prime, p < sqrt(2n)·log(5n) ∧ (p·n + primeCounting p) prime` — for every `n` there is a **prime `p`
   below an explicit bound** such that `p·n + π(p)` is itself prime.

These are independent in kind: (1) is a sign condition, (2) excludes a specific value, and (3) is a substantial
existence-with-bounds statement about primes. None implies another — positivity permits the value `1`, excluding `1`
says nothing about sign, and (3) concerns a different quantity entirely (`p` and `π(p)`). So each is separately
attackable, with (3) clearly the hard part and now isolated. `main` regroups them.
-/

namespace OMA.R_oeis_a237453_R1

open OMA.S_oeis_a237453

/-- Terms beyond `4` are positive. -/
def H1 : Prop := ∀ n : ℕ, 4 < n → 0 < a n

/-- Terms beyond `144` are not equal to `1`. -/
def H2 : Prop := ∀ n : ℕ, 144 < n → a n ≠ 1

/-- A bounded prime-existence statement for every positive `n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (p * n + Nat.primeCounting p).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237453.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237453_R1
