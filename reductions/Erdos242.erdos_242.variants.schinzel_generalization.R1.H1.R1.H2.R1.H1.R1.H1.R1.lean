import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction of Erdos242.erdos_242.variants.schinzel_generalization.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @kingsznhone
-- Separates the open 1 mod 420 residue class from the explicitly solvable 121 mod 420 class.

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop, p.Prime → p % 420 = 1 →
    (∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (5 ∣ q + 1)) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / (420 * k + 121) : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 →
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, Filter.eventually_ge_atTop 541] with p hp hlarge
  intro hprime hmod hdiv
  rcases hmod with hmod | hmod
  · exact hp hprime hmod hdiv
  · have heq : p = 420 * (p / 420) + 121 := by omega
    have hk : 1 ≤ p / 420 := by omega
    have hpq : (p : ℚ) = 420 * (p / 420 : ℕ) + 121 := by exact_mod_cast heq
    simpa only [hpq] using h2 (p / 420) hk

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1_H1_R1
