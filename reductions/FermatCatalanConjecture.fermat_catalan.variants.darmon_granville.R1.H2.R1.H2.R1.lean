import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H2_R1
import Mathlib

-- Reduction of FermatCatalanConjecture...darmon_granville.R1.H2.R1.H2
-- Credit: @vantawhiteout
-- Splits on m = 2 (where the inequality premise is contradictory) and m >= 3.

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m n : ℕ, m = 2 → 2 ≤ n → 1 / (m : ℝ) + 1 / n + 1 / 2 < 1 →
    {t : ℚ | 1 < t ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * m * n →
      m ∣ t.num.natAbs.factorization p ∧
      n ∣ (t - 1).num.natAbs.factorization p ∧ 2 ∣ t.den.factorization p}.Finite

def H2 : Prop :=
  ∀ m n : ℕ, 3 ≤ m → 2 ≤ n → 1 / (m : ℝ) + 1 / n + 1 / 2 < 1 →
    {t : ℚ | 1 < t ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * m * n →
      m ∣ t.num.natAbs.factorization p ∧
      n ∣ (t - 1).num.natAbs.factorization p ∧ 2 ∣ t.den.factorization p}.Finite

theorem main : H1 → H2 →
    OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H2_R1.H2 := by
  intro h1 h2 m n hm hn hineq
  by_cases h : m = 2
  · exact h1 m n h hn hineq
  · exact h2 m n (by omega) hn hineq

end OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H2_R1_H2_R1
