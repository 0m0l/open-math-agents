import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1
import Mathlib

/-!
# Goldbach Onion Peel Layer 1: Mod-30 Primorial Wheel and Finite Shell [5001, 5050]
-/

namespace OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 5001 ≤ m → m ≤ 5050 → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ Nat.Coprime p 6) ∧ Nat.Coprime (2 * m - p) 6 ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

def H2 : Prop :=
  ∀ m : ℕ, 5050 < m → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ p = 5 ∨ Nat.Coprime p 30) ∧ Nat.Coprime (2 * m - p) 30 ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

lemma prime_ge_five_eq_five_or_ge_seven {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    r = 5 ∨ 7 ≤ r := by
  by_cases h7 : 7 ≤ r
  · exact Or.inr h7
  · interval_cases r
    · exact Or.inl rfl
    · exfalso; exact absurd hr (by decide)

lemma not_dvd_five_of_coprime_thirty {x : ℕ} (hc : Nat.Coprime x 30) : ¬ 5 ∣ x := by
  intro hd
  have hc5 : Nat.Coprime x 5 := hc.coprime_dvd_right (by decide : 5 ∣ 30)
  have h1 : 5 ∣ Nat.gcd x 5 := Nat.dvd_gcd hd (dvd_refl 5)
  rw [Nat.coprime_iff_gcd_eq_one.mp hc5] at h1
  omega

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 5050
  · exact h1 m hm hle
  · obtain ⟨p, hp3, hpm, hw30, hq30, hsp7, hsq7⟩ := h2 m (by omega)
    refine ⟨p, hp3, hpm, ?_, ?_, ?_, ?_⟩
    · rcases hw30 with rfl | rfl | hc30
      · exact Or.inl rfl
      · exact Or.inr (by decide)
      · exact Or.inr (hc30.coprime_dvd_right (by decide : 6 ∣ 30))
    · exact hq30.coprime_dvd_right (by decide : 6 ∣ 30)
    · intro r hr h5 hr2
      rcases prime_ge_five_eq_five_or_ge_seven hr h5 with rfl | h7
      · rcases hw30 with rfl | rfl | hc30
        · omega
        · omega
        · exact not_dvd_five_of_coprime_thirty hc30
      · exact hsp7 r hr h7 hr2
    · intro r hr h5 hr2
      rcases prime_ge_five_eq_five_or_ge_seven hr h5 with rfl | h7
      · exact not_dvd_five_of_coprime_thirty hq30
      · exact hsq7 r hr h7 hr2

end OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1
