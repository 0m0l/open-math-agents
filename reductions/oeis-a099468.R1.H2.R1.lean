import OMAReductions.R_oeis_a099468_R1

namespace OMA.R_oeis_a099468_R1_H2_R1

open OMA.S_oeis_a099468

/-- Rules out all odd integers in `400 < n ≤ 430` via explicit prime values `m(n, k) = n + 2k(k - 1) < 2n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 430 → Odd n → Good n → n ∈ terms

/-- Remaining open odd tail `430 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 430 < n → Odd n → Good n → n ∈ terms

theorem main : H1 → H2 → OMA.R_oeis_a099468_R1.H2 := by
  intro h1 h2 n hn ho hg
  by_cases hle : n ≤ 430
  · exact h1 n hn hle ho hg
  · exact h2 n (by omega) ho hg

end OMA.R_oeis_a099468_R1_H2_R1
