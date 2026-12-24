import OMAReductions.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction mo-439892.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1: finite ranges
-- 2000000 < p <= 2500000 and 2500000 < p <= 3000000, plus remaining range
-- with 211, 223, 229, 241, 271, 277, 283 also removed as small prime summands.
-- Credit: @bigdegenenergy

namespace OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-- First finite range, closed by explicit prime pairs. -/
def H1 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 2000000 < p → p ≤ 2500000 →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

/-- Second finite range, closed by explicit prime pairs. -/
def H2 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 2500000 < p → p ≤ 3000000 →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

/-- Remaining range above 3000000 with small prime summands peeled. -/
def H3 : Prop :=
  OMA.S_mo_439892.GoldbachWith (fun p => p = 1 ∨ p.Prime) →
    ∀ p : ℕ, p.Prime → p % 6 = 1 → ¬ (p - 2).Prime → 3000000 < p →
      ¬ (p - 6).Prime → ¬ (p - 12).Prime → ¬ (p - 18).Prime →
      ¬ (p - 30).Prime → ¬ (p - 36).Prime → ¬ (p - 42).Prime →
      ¬ (p - 60).Prime → ¬ (p - 66).Prime → ¬ (p - 72).Prime →
      ¬ (p - 78).Prime → ¬ (p - 96).Prime → ¬ (p - 102).Prime →
      ¬ (p - 108).Prime → ¬ (p - 126).Prime → ¬ (p - 138).Prime →
      ¬ (p - 150).Prime → ¬ (p - 156).Prime → ¬ (p - 162).Prime →
      ¬ (p - 180).Prime → ¬ (p - 192).Prime → ¬ (p - 198).Prime →
      ¬ (p - 210).Prime → ¬ (p - 222).Prime → ¬ (p - 228).Prime →
      ¬ (p - 240).Prime → ¬ (p - 270).Prime → ¬ (p - 276).Prime →
      ¬ (p - 282).Prime →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = p + 1

theorem main : H1 → H2 → H3 → OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 hg p hp h6 htw hgt o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20
  by_cases hle1 : p ≤ 2500000
  · exact h1 hg p hp h6 htw (by omega) hle1
  · by_cases hle2 : p ≤ 3000000
    · exact h2 hg p hp h6 htw (by omega) hle2
    · by_cases g0 : (p - 210).Prime
      · exact ⟨211, p - 210, by norm_num, g0, by omega⟩
      · by_cases g1 : (p - 222).Prime
        · exact ⟨223, p - 222, by norm_num, g1, by omega⟩
        · by_cases g2 : (p - 228).Prime
          · exact ⟨229, p - 228, by norm_num, g2, by omega⟩
          · by_cases g3 : (p - 240).Prime
            · exact ⟨241, p - 240, by norm_num, g3, by omega⟩
            · by_cases g4 : (p - 270).Prime
              · exact ⟨271, p - 270, by norm_num, g4, by omega⟩
              · by_cases g5 : (p - 276).Prime
                · exact ⟨277, p - 276, by norm_num, g5, by omega⟩
                · by_cases g6 : (p - 282).Prime
                  · exact ⟨283, p - 282, by norm_num, g6, by omega⟩
                  · exact h3 hg p hp h6 htw (by omega) o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 g0 g1 g2 g3 g4 g5 g6

end OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
