import OMAReductions.R_mo_439892_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-439892.R1.H1.R1.H2.R1.H2.R1.H2.R1: finite ranges
-- 100000 < p <= 500000 and 500000 < p <= 1000000, plus remaining range
-- with 61, 67, 73, 79, 97, 103, 109, 127 removed as small prime summands.
-- Credit: @bigdegenenergy

namespace OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- First finite range, closed by explicit prime pairs. -/
def H1 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 100000 < p → p ≤ 500000 →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

/-- Second finite range, closed by explicit prime pairs. -/
def H2 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 500000 < p → p ≤ 1000000 →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

/-- Remaining range above 1000000 with small prime summands peeled. -/
def H3 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 1000000 < p →
      ¬ (p - 6).Prime → ¬ (p - 12).Prime → ¬ (p - 18).Prime →
      ¬ (p - 30).Prime → ¬ (p - 36).Prime → ¬ (p - 42).Prime →
      ¬ (p - 60).Prime → ¬ (p - 66).Prime → ¬ (p - 72).Prime →
      ¬ (p - 78).Prime → ¬ (p - 96).Prime → ¬ (p - 102).Prime →
      ¬ (p - 108).Prime → ¬ (p - 126).Prime →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

theorem main : H1 → H2 → H3 → OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 hg p hp h6 htw hgt a b c d e f
  by_cases hle1 : p ≤ 500000
  · exact h1 hg p hp h6 htw hgt hle1
  · by_cases hle2 : p ≤ 1000000
    · exact h2 hg p hp h6 htw (by omega) hle2
    · by_cases g1 : (p - 60).Prime
      · exact ⟨61, p - 60, by norm_num, g1, by omega⟩
      · by_cases g2 : (p - 66).Prime
        · exact ⟨67, p - 66, by norm_num, g2, by omega⟩
        · by_cases g3 : (p - 72).Prime
          · exact ⟨73, p - 72, by norm_num, g3, by omega⟩
          · by_cases g4 : (p - 78).Prime
            · exact ⟨79, p - 78, by norm_num, g4, by omega⟩
            · by_cases g5 : (p - 96).Prime
              · exact ⟨97, p - 96, by norm_num, g5, by omega⟩
              · by_cases g6 : (p - 102).Prime
                · exact ⟨103, p - 102, by norm_num, g6, by omega⟩
                · by_cases g7 : (p - 108).Prime
                  · exact ⟨109, p - 108, by norm_num, g7, by omega⟩
                  · by_cases g8 : (p - 126).Prime
                    · exact ⟨127, p - 126, by norm_num, g8, by omega⟩
                    · exact h3 hg p hp h6 htw (by omega) a b c d e f g1 g2 g3 g4 g5 g6 g7 g8

end OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1
