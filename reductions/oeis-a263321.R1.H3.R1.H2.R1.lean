import OMAReductions.R_oeis_a263321_R1_H3_R1

namespace OMA.R_oeis_a263321_R1_H3_R1_H2_R1

open OMA.S_oeis_a263321 (a)

/-- Even `n > 10`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 < n → Even n →
    4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n →
    8 ∣ a n →
    False

/-- Odd `n > 10`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → Odd n →
    4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n →
    8 ∣ a n →
    False

theorem main : H1 → H2 → OMA.R_oeis_a263321_R1_H3_R1.H2 := by
  intro h1 h2 n hgt hle hdvd
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hgt he hle hdvd
  · exact h2 n hgt ho hle hdvd

end OMA.R_oeis_a263321_R1_H3_R1_H2_R1
