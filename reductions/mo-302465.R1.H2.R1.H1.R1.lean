import OMAReductions.R_mo_302465_R1_H2_R1

namespace OMA.R_mo_302465_R1_H2_R1_H1_R1

/-- Even case of `mo-302465.R1.H2.R1.H1`. -/
def H1 : Prop :=
  ∀ b : ℕ, Even b → b ≠ 0 → b ≠ 40 →
    ∃ w y z : ℤ, ((128 * b + 97 : ℕ) : ℤ) = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2

/-- Odd case of `mo-302465.R1.H2.R1.H1`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → b ≠ 0 → b ≠ 40 →
    ∃ w y z : ℤ, ((128 * b + 97 : ℕ) : ℤ) = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R1.H1 := by
  intro h1 h2 b
  rcases Nat.even_or_odd b with he | ho
  · exact h1 b he
  · exact h2 b ho

end OMA.R_mo_302465_R1_H2_R1_H1_R1
