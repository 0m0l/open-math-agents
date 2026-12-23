import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset

/-- Exclude the two complete windows containing 107 but no 61 or 73. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (· ≤ 127) ≠ {5,11,19,23,31,37,43} ∪ ({107} : Finset ℕ) ∧
    T.filter (· ≤ 127) ≠ {5,11,19,23,31,37,43} ∪ ({107,127} : Finset ℕ)

/-- Exclude the other twelve windows different from the required set. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ E ∈ ({∅, {47}, {53}, {61}, {71}, {73}, {107}, {127},
    {53,127}, {61,107}, {61,127}, {71,127}, {73,107}, {73,127}, {107,127}} : Finset (Finset ℕ)),
    E ≠ ({73,127} : Finset ℕ) → E ≠ ({107} : Finset ℕ) → E ≠ ({107,127} : Finset ℕ) →
    T.filter (· ≤ 127) ≠ {5,11,19,23,31,37,43} ∪ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro pair rest p prime high residue far T allowed balance E listed different window
  by_cases only : E = ({107} : Finset ℕ)
  · exact (pair p prime high residue far T allowed balance).1 (only ▸ window)
  by_cases both : E = ({107,127} : Finset ℕ)
  · exact (pair p prime high residue far T allowed balance).2 (both ▸ window)
  exact rest p prime high residue far T allowed balance E listed different only both window

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
