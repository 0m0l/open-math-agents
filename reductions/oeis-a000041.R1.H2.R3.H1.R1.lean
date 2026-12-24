import OMAReductions.R_oeis_a000041_R1_H2_R3

open Finset
namespace OMA.R_oeis_a000041_R1_H2_R3_H1_R1

/-- Even case of `oeis-a000041.R1.H2.R3.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 602542 ≤ n → n ≤ 602542 + 2*2^128 →
    ∃ s : Finset ℕ, (∀ v ∈ s, v < 2^128 ∧
      (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ 1 < Nat.gcd v 4296227845) ∧
      (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬u ∣ v) ∧ ∑ v ∈ s,v = n

/-- Odd case of `oeis-a000041.R1.H2.R3.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 602542 ≤ n → n ≤ 602542 + 2*2^128 →
    ∃ s : Finset ℕ, (∀ v ∈ s, v < 2^128 ∧
      (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ 1 < Nat.gcd v 4296227845) ∧
      (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬u ∣ v) ∧ ∑ v ∈ s,v = n

theorem main : H1 → H2 → OMA.R_oeis_a000041_R1_H2_R3.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a000041_R1_H2_R3_H1_R1
