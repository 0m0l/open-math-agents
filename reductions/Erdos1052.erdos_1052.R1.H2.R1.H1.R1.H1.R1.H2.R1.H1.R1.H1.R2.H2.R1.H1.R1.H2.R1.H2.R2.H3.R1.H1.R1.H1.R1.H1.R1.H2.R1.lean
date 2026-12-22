import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset

/-- Every solution with this seed realizes one of the finite windows. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (· ≤ 43) = {5,11,19,23,31,37,43} →
    ∃ E ∈ ({∅, {47}, {53}, {61}, {71}, {73}, {107}, {127},
    {53,127}, {61,107}, {61,127}, {71,127}, {73,107}, {73,127}, {107,127}} : Finset (Finset ℕ)), T.filter (· ≤ 127) = {5,11,19,23,31,37,43} ∪ E

/-- Exclude the windows other than the one with both 73 and 127. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ E ∈ ({∅, {47}, {53}, {61}, {71}, {73}, {107}, {127},
    {53,127}, {61,107}, {61,127}, {71,127}, {73,107}, {73,127}, {107,127}} : Finset (Finset ℕ)), E ≠ ({73,127} : Finset ℕ) → T.filter (· ≤ 127) ≠ {5,11,19,23,31,37,43} ∪ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro cover exclude p prime high residue far T allowed balance window
  obtain ⟨E, listed, window127⟩ := cover p prime high residue far T allowed balance window
  have wanted : E = ({73,127} : Finset ℕ) := by
    by_contra different
    exact exclude p prime high residue far T allowed balance E listed different window127
  rw [window127, wanted]
  decide +kernel

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
