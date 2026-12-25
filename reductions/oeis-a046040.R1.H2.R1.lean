import OMAReductions.R_oeis_a046040_R1

/-!
Split tail 10^16 < n at 10^16 + 300.
-/

namespace OMA.R_oeis_a046040_R1_H2_R1

open OMA.S_oeis_a046040

def H1 : Prop :=
  ∀ n : ℕ, 10^16 < n → n ≤ 10^16 + 300 → IsSumOfPosCubes 6 n → ∃ k < 6, IsSumOfPosCubes k n

def H2 : Prop :=
  ∀ n : ℕ, 10^16 + 300 < n → IsSumOfPosCubes 6 n → ∃ k < 6, IsSumOfPosCubes k n

theorem main : H1 → H2 → OMA.R_oeis_a046040_R1.H2 := by
  intro h1 h2 n hn hs
  by_cases hle : n ≤ 10^16 + 300
  · exact h1 n hn hle hs
  · exact h2 n (by omega) hs

end OMA.R_oeis_a046040_R1_H2_R1
