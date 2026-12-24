import OMAReductions.R_oeis_a243889_R1

/-!
Split tail 30 ≤ n at n = 100.
-/

namespace OMA.R_oeis_a243889_R1_H2_R1

open OMA.S_oeis_a243889

def H1 : Prop :=
  ∀ n : ℕ, 30 ≤ n → n ≤ 100 → ¬ Even n → (f n).Prime → f n ≠ 2281 → ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ¬ Even n → (f n).Prime → f n ≠ 2281 → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a243889_R1.H2 := by
  intro h1 h2 n hn hev hf hne
  by_cases hle : n ≤ 100
  · exact h1 n hn hle hev hf hne
  · exact h2 n (by omega) hev hf hne

end OMA.R_oeis_a243889_R1_H2_R1
