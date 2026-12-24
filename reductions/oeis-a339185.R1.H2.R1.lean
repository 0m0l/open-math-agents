import OMAReductions.R_oeis_a339185_R1

/-!
Split tail 14 < n at n = 50.
-/

namespace OMA.R_oeis_a339185_R1_H2_R1

open OMA.S_oeis_a339185

def H1 : Prop :=
  ∀ n : ℕ, 14 < n → n ≤ 50 → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

theorem main : H1 → H2 → OMA.R_oeis_a339185_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 50
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a339185_R1_H2_R1
