import OMAReductions.R_oeis_a364294_R1
import Mathlib

/-!
# Splitting `oeis-a364294.R1.H1` by the size of the prime product

`R1.H1` excludes the two-prime branch of the A163511 fixed-point classification in the range
`14 ≤ i+j`, `2 ≤ a+b`, `a+b+1 < 2(i+j)`.  The two sides are
`LHS = P(i+j)^(a+1) * P(j)^b` and `RHS = 2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1`.

`H1`/`H2` are the two regimes where a one-sided size bound closes the inequality.
The lower bound `P(n) ≥ n+2` (`Nat.add_two_le_nth_prime`) closes `H2` (`LHS > RHS`), while
`P(n)^2 ≤ 2^n` for `n ≥ 14` (`private lemma square_P` of
`reductions/oeis-a364294.R1.lean`, line 217, together with `next_P_le`, line 152)
closes `H1` (`LHS < RHS`). `H3` is the residual regime where the two sides are of the
same size; no one-sided inequality can decide it and it is the open core.
-/

namespace OMA.R_oeis_a364294_R1_H1_R1

/-- Small-product regime: `a*(i+j-2) + 2*b*j < i+j` forces `LHS < RHS`. -/
def H1 : Prop := ∀ a i b j : ℕ, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
  a*(i+j-2) + 2*b*j < i+j →
  Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b ≠
    2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1

/-- Large-product regime: `2^(a+b+i+j+1) ≤ (i+j+2)^(a+1)*(j+2)^b` forces `LHS > RHS`. -/
def H2 : Prop := ∀ a i b j : ℕ, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
  2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
  Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b ≠
    2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1

/-- Residual (balanced) regime: this is the open core of `R1.H1`. -/
def H3 : Prop := ∀ a i b j : ℕ, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
  a+b+1 < 2*(i+j) →
  ¬ a*(i+j-2) + 2*b*j < i+j →
  ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
  Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b ≠
    2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a364294_R1.H1 := by
  intro h1 h2 h3 a i b j hi hb hj hs hab hbound
  by_cases hsmall : a*(i+j-2) + 2*b*j < i+j
  · exact h1 a i b j hi hb hj hs hab hsmall
  by_cases hlarge : 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b
  · exact h2 a i b j hi hb hj hs hab hlarge
  · exact h3 a i b j hi hb hj hs hab hbound hsmall hlarge

end OMA.R_oeis_a364294_R1_H1_R1
