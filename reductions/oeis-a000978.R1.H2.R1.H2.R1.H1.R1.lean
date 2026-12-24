import OMAReductions.R_oeis_a000978_R1_H2_R1_H2_R1

open OMA.S_oeis_a000978
namespace OMA.R_oeis_a000978_R1_H2_R1_H2_R1_H1_R1

/-- Even case of `oeis-a000978.R1.H2.R1.H2.R1.H1`. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → ∃ p : ℕ, m < p ∧ IsWagstaffExp p

/-- Odd case of `oeis-a000978.R1.H2.R1.H2.R1.H1`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → ∃ p : ℕ, m < p ∧ IsWagstaffExp p

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m he
  · exact h2 m ho

end OMA.R_oeis_a000978_R1_H2_R1_H2_R1_H1_R1
