import OMAReductions.R_mo_439892_R1_H1_R1
import Mathlib

-- Reduction mo-439892.R1.H1.R1.H2.R1: a finite range 3000 < p <= 20000,
-- plus the remaining range with 7, 13 and 19 removed as small prime summands.
-- Credit: @bigdegenenergy

namespace OMA.R_mo_439892_R1_H1_R1_H2_R1

/-- The finite range, closed by explicit prime pairs. -/
def H1 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 3000 < p → p ≤ 20000 →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

/-- The remaining range (the open core). -/
def H2 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 20000 < p →
      ¬ (p - 6).Prime → ¬ (p - 12).Prime → ¬ (p - 18).Prime →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

theorem main : H1 → H2 → OMA.R_mo_439892_R1_H1_R1.H2 := by
  intro h1 h2 hg p hp h6 htw hgt
  by_cases hle : p ≤ 20000
  · exact h1 hg p hp h6 htw hgt hle
  · by_cases a : (p - 6).Prime
    · exact ⟨7, p - 6, by norm_num, a, by omega⟩
    · by_cases b : (p - 12).Prime
      · exact ⟨13, p - 12, by norm_num, b, by omega⟩
      · by_cases c : (p - 18).Prime
        · exact ⟨19, p - 18, by norm_num, c, by omega⟩
        · exact h2 hg p hp h6 htw (by omega) a b c

end OMA.R_mo_439892_R1_H1_R1_H2_R1
