import OMAReductions.R_oeis_a003313_R1

/-
  Finite settlement of the addition-chain lower bound for inputs 31 < n <= 256
  of binary weight at least 3, leaving the unbounded tail n > 256 as a leftover.
-/

namespace OMA.R_oeis_a003313_R1_H2_R1

open OMA.S_oeis_a003313

/-- The addition-chain lower bound on the finite range 31 < n <= 256 of weight at least 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 31 < n → n ≤ 256 → 2 < binaryWeight n → ∀ (r : ℕ) (c : ℕ → ℕ),
    IsAdditionChain n r c → Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r

/-- The addition-chain lower bound for n > 256 of weight at least 3. -/
def H2 : Prop :=
  ∀ n : ℕ, 256 < n → 2 < binaryWeight n → ∀ (r : ℕ) (c : ℕ → ℕ),
    IsAdditionChain n r c → Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r

theorem main : H1 → H2 → OMA.R_oeis_a003313_R1.H2 := by
  intro h1 h2 n hn hw r c h
  rcases Nat.lt_or_ge 256 n with hgt | hle
  · exact h2 n hgt hw r c h
  · exact h1 n hn hle hw r c h

end OMA.R_oeis_a003313_R1_H2_R1
