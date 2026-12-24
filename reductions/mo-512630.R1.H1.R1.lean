import OMAReductions.R_mo_512630_R1

namespace OMA.R_mo_512630_R1_H1_R1

/-- Residue class `m % 3 = 0` of `mo-512630.R1.H1`. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 3 = 0 → 0 < m → Odd m → ¬IsSquare m → ¬ 9 ∣ m →
    (∀ r : ℕ, r.Prime → r ∣ m → r=3 ∨ 3 ∣ r-1) →
    ∃ P : ℕ, ∀ p ≥ P, p.Prime → ∀ t : ℕ, t^2+3 ≠ 4*m*p^2

/-- Residue class `m % 3 = 1` of `mo-512630.R1.H1`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 3 = 1 → 0 < m → Odd m → ¬IsSquare m → ¬ 9 ∣ m →
    (∀ r : ℕ, r.Prime → r ∣ m → r=3 ∨ 3 ∣ r-1) →
    ∃ P : ℕ, ∀ p ≥ P, p.Prime → ∀ t : ℕ, t^2+3 ≠ 4*m*p^2

/-- Residue class `m % 3 = 2` of `mo-512630.R1.H1`. -/
def H3 : Prop :=
  ∀ m : ℕ, m % 3 = 2 → 0 < m → Odd m → ¬IsSquare m → ¬ 9 ∣ m →
    (∀ r : ℕ, r.Prime → r ∣ m → r=3 ∨ 3 ∣ r-1) →
    ∃ P : ℕ, ∀ p ≥ P, p.Prime → ∀ t : ℕ, t^2+3 ≠ 4*m*p^2

theorem main : H1 → H2 → H3 → OMA.R_mo_512630_R1.H1 := by
  intro h1 h2 h3 m
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 m hm
  · exact h2 m hm
  · exact h3 m hm

end OMA.R_mo_512630_R1_H1_R1
