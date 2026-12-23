import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1

open Finset

/-- The seven required primes determine the prefix up to 127. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    5 ∈ T → 11 ∈ T → 19 ∈ T → 23 ∈ T → 31 ∈ T → 37 ∈ T → 43 ∈ T →
    T.filter (· ≤ 127) = {5,11,19,23,31,37,43,73,127}

/-- This prefix extends to one of two windows up to 1531. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (· ≤ 127) = {5,11,19,23,31,37,43,73,127} →
    T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,991,1531} ∨
    T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,1471,1531}

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H1 := by
  intro classify extend p prime high residue far T allowed balance mem5 mem11 mem19 mem23 mem31 mem37 mem43
  exact extend p prime high residue far T allowed balance
    (classify p prime high residue far T allowed balance mem5 mem11 mem19 mem23 mem31 mem37 mem43)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1
