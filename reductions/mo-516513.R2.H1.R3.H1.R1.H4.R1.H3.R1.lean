import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the seven-to-nine prime branch of odd perfect cofactors divisible by nine by the exact
number of distinct prime factors. The seven-prime case is split again by divisibility by five,
in the same way as the six-prime parent branch: since 105 does not divide the cofactor and three
does, five excludes seven. Each leaf is a fixed-length abundancy problem, so the six-prime
certificate framework ports with the prime count raised by one.
-/

namespace OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1

/-- Seven distinct prime factors, divisible by 45, avoiding seven. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 9 ∣ m → 5 ∣ m → ¬ 7 ∣ m → m.primeFactors.card = 7 → ¬ Nat.Perfect m

/-- Seven distinct prime factors, divisible by nine, avoiding five. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 9 ∣ m → ¬ 5 ∣ m → m.primeFactors.card = 7 → ¬ Nat.Perfect m

/-- Eight distinct prime factors, divisible by nine and avoiding 105. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → 9 ∣ m → ¬ 105 ∣ m → m.primeFactors.card = 8 → ¬ Nat.Perfect m

/-- Nine distinct prime factors, divisible by nine and avoiding 105. -/
def H4 : Prop :=
  ∀ m : ℕ, Odd m → 9 ∣ m → ¬ 105 ∣ m → m.primeFactors.card = 9 → ¬ Nat.Perfect m

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 m hodd h9 hno105 hlo hhi hperf
  have hthree : 3 ∣ m := (by norm_num : 3 ∣ 9).trans h9
  by_cases hc7 : m.primeFactors.card = 7
  · by_cases h5 : 5 ∣ m
    · have hno7 : ¬ 7 ∣ m := by
        intro h7
        have h15 : 15 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hthree h5
        exact hno105 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h15 h7)
      exact h1 m hodd h9 h5 hno7 hc7 hperf
    · exact h2 m hodd h9 h5 hc7 hperf
  · by_cases hc8 : m.primeFactors.card = 8
    · exact h3 m hodd h9 hno105 hc8 hperf
    · exact h4 m hodd h9 hno105 (by omega) hperf

end OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1
