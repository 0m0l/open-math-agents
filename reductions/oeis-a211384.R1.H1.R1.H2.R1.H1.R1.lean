import OMAReductions.R_oeis_a211384_R1_H1_R1_H2_R1

/-!
For A211384, shared factors of small divisor terms at two consecutive
indices rule out four residue classes in the odd non-prime-power branch.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a211384_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a211384

theorem residue_obstruction (n : ℕ) (hn : 26 ≤ n)
    (h : n % 44 = 33 ∨ n % 66 = 55 ∨ n % 234 = 91 ∨ n % 418 = 133) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  rcases h with h | h | h | h
  · exact OMA.R_oeis_a211384_R1_H1_R1_H2_R1.non_coprime_divisor_obstruction
      (d := 11) (e := 4) (by omega) (by omega) (by omega) (by decide +kernel)
  · exact OMA.R_oeis_a211384_R1_H1_R1_H2_R1.non_coprime_divisor_obstruction
      (d := 11) (e := 6) (by omega) (by omega) (by omega) (by decide +kernel)
  · exact OMA.R_oeis_a211384_R1_H1_R1_H2_R1.non_coprime_divisor_obstruction
      (d := 13) (e := 18) (by omega) (by omega) (by omega) (by decide +kernel)
  · exact OMA.R_oeis_a211384_R1_H1_R1_H2_R1.non_coprime_divisor_obstruction
      (d := 19) (e := 22) (by omega) (by omega) (by omega) (by decide +kernel)

/-- The residual 1-mod-4 branch; four residue exclusions removed. -/
def H1 : Prop :=
  ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n →
    ¬ IsPrimePow (a (n - 1) + 1) → ¬ 3 ∣ n →
    (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
    n % 4 = 1 → n % 44 ≠ 33 → n % 66 ≠ 55 → n % 234 ≠ 91 → n % 418 ≠ 133 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

/-- The residual 3-mod-4 branch; even moduli not divisible by four mix both branches. -/
def H2 : Prop :=
  ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n →
    ¬ IsPrimePow (a (n - 1) + 1) → ¬ 3 ∣ n →
    (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
    n % 4 = 3 → n % 66 ≠ 55 → n % 234 ≠ 91 → n % 418 ≠ 133 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

theorem main : H1 → H2 → OMA.R_oeis_a211384_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn hodd hnpp htpp hn3 hcop
  by_cases h : n % 44 = 33 ∨ n % 66 = 55 ∨ n % 234 = 91 ∨ n % 418 = 133
  · exact residue_obstruction n hn h
  · push_neg at h
    by_cases h4 : n % 4 = 1
    · exact h1 n hn hodd hnpp htpp hn3 hcop h4 h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact h2 n hn hodd hnpp htpp hn3 hcop (by omega) h.2.1 h.2.2.1 h.2.2.2

end OMA.R_oeis_a211384_R1_H1_R1_H2_R1_H1_R1
