import OMAReductions.R_oeis_a214625_R1_H2_R3

namespace OMA.R_oeis_a214625_R1_H2_R3_H2_R1

open OMA.S_oeis_a214625 (fdCount g)

/-- Even `n > 100` with exactly 3 Fermi-Dirac factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → Even n → fdCount n = 3 → ∃ i : ℕ, fdCount (g^[i] n) = 1

/-- Odd `n > 100` with exactly 3 Fermi-Dirac factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n → fdCount n = 3 → ∃ i : ℕ, fdCount (g^[i] n) = 1

theorem main : H1 → H2 → OMA.R_oeis_a214625_R1_H2_R3.H2 := by
  intro h1 h2 n hgt hfd
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hgt he hfd
  · exact h2 n hgt ho hfd

end OMA.R_oeis_a214625_R1_H2_R3_H2_R1
