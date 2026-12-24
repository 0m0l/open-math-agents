import OMAReductions.R_oeis_a354532_R1_H3_R1

-- Reduction oeis-a354532.R1.H3.R1.H2.R1 of step oeis-a354532.R1.H3.R1.H2
-- Credit: @Genovia35

/-!
# oeis-a354532.R1.H3.R1.H2: split off the finite band `50 ≤ k ≤ 288`

* `H1`: the finite band `50 ≤ k ≤ 288`. Each composite `k` there has a prime divisor
  `d ∈ {7, 11, 13}`. A prime `p ∈ {127, 23, 8191}` divides `2^d - 1` and therefore `2^k - 1`.
  The number `2^(k+1) + p - 2` has a factor `r > 1` coprime to `p!`, so it is not `p`-smooth.
* `H2`: the open tail `k > 288`.
-/

namespace OMA.R_oeis_a354532_R1_H3_R1_H2_R1

open OMA.S_oeis_a354532

/-- The finite band `50 ≤ k ≤ 288`. -/
def H1 : Prop :=
  ∀ k : ℕ, 50 ≤ k → k ≤ 288 → Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → A354532 k → k.Prime

/-- The open tail `k > 288`. -/
def H2 : Prop :=
  ∀ k : ℕ, 288 < k → Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → A354532 k → k.Prime

theorem main : H1 → H2 → OMA.R_oeis_a354532_R1_H3_R1.H2 := by
  intro h1 h2 k hodd h3 h5 _ hk hA
  rcases Nat.lt_or_ge 288 k with hN | hN
  · exact h2 k hN hodd h3 h5 hA
  · exact h1 k hk hN hodd h3 h5 hA

end OMA.R_oeis_a354532_R1_H3_R1_H2_R1
