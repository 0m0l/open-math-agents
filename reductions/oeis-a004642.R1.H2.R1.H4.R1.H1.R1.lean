import OMAReductions.R_oeis_a004642_R1_H2_R1_H4_R1

namespace OMA.R_oeis_a004642_R1_H2_R1_H4_R1_H1_R1

/-- Even case of `oeis-a004642.R1.H2.R1.H4.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 2*3^20 ≤ n →
    n%1458 ∈ [1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289] →
    ∃ k ≤ 2^n, 2^k * Nat.choose (2*2^n+1) k % 3 = 2

/-- Odd case of `oeis-a004642.R1.H2.R1.H4.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2*3^20 ≤ n →
    n%1458 ∈ [1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289] →
    ∃ k ≤ 2^n, 2^k * Nat.choose (2*2^n+1) k % 3 = 2

theorem main : H1 → H2 → OMA.R_oeis_a004642_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a004642_R1_H2_R1_H4_R1_H1_R1
