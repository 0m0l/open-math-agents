import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

open Finset

/-- Большое решение плотного случая попадает в одно из двух точных окон. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2^p + 1) * (∏ r ∈ T, (r+1)) = 2^(p-3*4) * 9^4 * (∏ r ∈ T, r) →
    5 ∈ T → 11 ∈ T → 19 ∈ T → 23 ∈ T → 31 ∈ T → 37 ∈ T → 43 ∈ T →
    T.filter (· ≤ 1531) = {5, 11, 19, 23, 31, 37, 43, 73, 127, 383, 991, 1531} ∨
      T.filter (· ≤ 1531) = {5, 11, 19, 23, 31, 37, 43, 73, 127, 383, 1471, 1531}

/-- Исключение префикса с 991 при фиксированной границе. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2^p + 1) * (∏ r ∈ T, (r+1)) = 2^(p-3*4) * 9^4 * (∏ r ∈ T, r) →
    T.filter (· ≤ 1531) = {5, 11, 19, 23, 31, 37, 43, 73, 127, 383, 991, 1531} → False

/-- Исключение префикса с 1471 при той же границе. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2^p + 1) * (∏ r ∈ T, (r+1)) = 2^(p-3*4) * 9^4 * (∏ r ∈ T, r) →
    T.filter (· ≤ 1531) = {5, 11, 19, 23, 31, 37, 43, 73, 127, 383, 1471, 1531} → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H1 := by
  intro classify exclude991 exclude1471
  refine ⟨2^128, ?_⟩
  intro p prime large residue T allowed balance mem5 mem11 mem19 mem23 mem31 mem37 mem43
  by_cases near : p ≤ 2^128
  · exact near
  · have far : 2^128 < p := Nat.lt_of_not_ge near
    rcases classify p prime large residue far T allowed balance
        mem5 mem11 mem19 mem23 mem31 mem37 mem43 with first | second
    · exact (exclude991 p prime large residue far T allowed balance first).elim
    · exact (exclude1471 p prime large residue far T allowed balance second).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
