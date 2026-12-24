import OMAReductions.R_mo_439892_R1_H1_R1_H2_R1
import Mathlib

-- Reduction mo-439892.R1.H1.R1.H2.R1.H2.R1: a finite range 20000 < p <= 100000,
-- plus the remaining range with 31, 37 and 43 also removed as small prime summands.
-- Credit: @bigdegenenergy

namespace OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1

/-- The finite range, closed by explicit prime pairs. -/
def H1 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 20000 < p → p ≤ 100000 →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

/-- The remaining range (the open core). -/
def H2 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 100000 < p →
      ¬ (p - 6).Prime → ¬ (p - 12).Prime → ¬ (p - 18).Prime →
      ¬ (p - 30).Prime → ¬ (p - 36).Prime → ¬ (p - 42).Prime →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

theorem main : H1 → H2 → OMA.R_mo_439892_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 hg p hp h6 htw hgt a b c
  by_cases hle : p ≤ 100000
  · exact h1 hg p hp h6 htw hgt hle
  · by_cases d : (p - 30).Prime
    · exact ⟨31, p - 30, by norm_num, d, by omega⟩
    · by_cases e : (p - 36).Prime
      · exact ⟨37, p - 36, by norm_num, e, by omega⟩
      · by_cases f : (p - 42).Prime
        · exact ⟨43, p - 42, by norm_num, f, by omega⟩
        · exact h2 hg p hp h6 htw (by omega) a b c d e f

end OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1
