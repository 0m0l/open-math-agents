import OMAReductions.R_oeis_a003679_R1_H2_R1

open OMA.S_oeis_a003679
open OMA.S_oeis_a003679
open OMA.S_oeis_a003679
namespace OMA.R_oeis_a003679_R1_H2_R1_H1_R1

/-- Even case of `oeis-a003679.R1.H2.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 1000000 < n → Squarefree (8*n+1) →
    ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
      2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2)

/-- Odd case of `oeis-a003679.R1.H2.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1000000 < n → Squarefree (8*n+1) →
    ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
      2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2)

theorem main : H1 → H2 → OMA.R_oeis_a003679_R1_H2_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a003679_R1_H2_R1_H1_R1
