import OMAReductions.R_mo_289137_R1

namespace OMA.R_mo_289137_R1_H1_R1

/-- Residue class `n % 3 = 0` of `mo-289137.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 0 < n → n % 2 = 0 →
    (∀ r d : ℕ, r.Prime → n = r*d →
      ¬ ((d % 2 = 0 ∧ d ≤ 512) ∨ (d+2).Prime)) →
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      (n : ℤ) = (a : ℤ)*b-(c : ℤ)*d

/-- Residue class `n % 3 = 1` of `mo-289137.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 0 < n → n % 2 = 0 →
    (∀ r d : ℕ, r.Prime → n = r*d →
      ¬ ((d % 2 = 0 ∧ d ≤ 512) ∨ (d+2).Prime)) →
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      (n : ℤ) = (a : ℤ)*b-(c : ℤ)*d

/-- Residue class `n % 3 = 2` of `mo-289137.R1.H1`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 0 < n → n % 2 = 0 →
    (∀ r d : ℕ, r.Prime → n = r*d →
      ¬ ((d % 2 = 0 ∧ d ≤ 512) ∨ (d+2).Prime)) →
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      (n : ℤ) = (a : ℤ)*b-(c : ℤ)*d

theorem main : H1 → H2 → H3 → OMA.R_mo_289137_R1.H1 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_mo_289137_R1_H1_R1
