import OMAReductions.R_oeis_a317357_R1_H2_R1

/-!
Split tail 2 < m at m = 300.
-/

namespace OMA.R_oeis_a317357_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 2 < m → m ≤ 300 → ¬ m.Prime → Squarefree m → (∀ p ∈ m.primeFactors, m / p ≡ 1 [MOD p]) → ¬ m.primeFactors.lcm (fun p => p - 1) ∣ m - 1

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ¬ m.Prime → Squarefree m → (∀ p ∈ m.primeFactors, m / p ≡ 1 [MOD p]) → ¬ m.primeFactors.lcm (fun p => p - 1) ∣ m - 1

theorem main : H1 → H2 → OMA.R_oeis_a317357_R1_H2_R1.H2 := by
  intro h1 h2 m hm hnp hsf hall
  by_cases hle : m ≤ 300
  · exact h1 m hm hle hnp hsf hall
  · exact h2 m (by omega) hnp hsf hall

end OMA.R_oeis_a317357_R1_H2_R1_H2_R1
