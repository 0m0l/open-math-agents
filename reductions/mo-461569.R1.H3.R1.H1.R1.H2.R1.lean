import OMAReductions.R_mo_461569_R1_H3_R1_H1_R1

namespace OMA.R_mo_461569_R1_H3_R1_H1_R1_H2_R1

/-- Even case of `mo-461569.R1.H3.R1.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 375501 < 50*k+2 →
    3 ≤ ((Nat.digits 10 (k*(25*k+2))).filter (· != 0)).length →
    (Nat.digits 10 (k*(25*k+2))).sum ≠ 5

/-- Odd case of `mo-461569.R1.H3.R1.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 375501 < 50*k+2 →
    3 ≤ ((Nat.digits 10 (k*(25*k+2))).filter (· != 0)).length →
    (Nat.digits 10 (k*(25*k+2))).sum ≠ 5

theorem main : H1 → H2 → OMA.R_mo_461569_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_461569_R1_H3_R1_H1_R1_H2_R1
