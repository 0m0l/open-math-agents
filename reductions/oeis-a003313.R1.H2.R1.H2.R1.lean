import OMAReductions.R_oeis_a003313_R1_H2_R1

open OMA.S_oeis_a003313
namespace OMA.R_oeis_a003313_R1_H2_R1_H2_R1

/-- Even case of `oeis-a003313.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 256 < n → 2 < binaryWeight n → ∀ (r : ℕ) (c : ℕ → ℕ),
    IsAdditionChain n r c → Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r

/-- Odd case of `oeis-a003313.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 256 < n → 2 < binaryWeight n → ∀ (r : ℕ) (c : ℕ → ℕ),
    IsAdditionChain n r c → Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r

theorem main : H1 → H2 → OMA.R_oeis_a003313_R1_H2_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a003313_R1_H2_R1_H2_R1
