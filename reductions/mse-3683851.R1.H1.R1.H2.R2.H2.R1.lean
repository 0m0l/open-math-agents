import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 100000000 ≤ p → p ≤ 450000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H2 : Prop :=
  ∀ p : ℕ, 450000000 < p → p ≤ 1000000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H3 : Prop :=
  (∀ p : ℕ, 1000000000 < p → p ≤ 1800000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p) ∧
  (∃ a b : ℕ, 127 ≤ a ∧ b ≤ 1800000000 ∧ a.Prime ∧ b.Prime ∧ a + 292 ≤ b ∧
    ∀ r : ℕ, a < r → r < b → ¬ r.Prime)

def H4 : Prop :=
  ∀ p q : ℕ, 1800000000 < p → p.Prime → q.Prime →
    Nat.Coprime p 30 → Nat.Coprime q 30 →
    2 ∣ q - p → 294 ≤ q - p →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    (∀ a b : ℕ, 127 ≤ a → a < p → a.Prime → b.Prime → a < b →
      (∀ r : ℕ, a < r → r < b → ¬ r.Prime) → b - a < q - p) →
    (q - p - 1) ^ 2 ≤ p

private lemma prime_mod_two_eq_one {p : ℕ} (hp : p.Prime) (hgt : 2 < p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact hodd

private lemma even_sub_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) : 2 ∣ q - p := by
  have hp1 : p % 2 = 1 := prime_mod_two_eq_one hp hp2
  have hq1 : q % 2 = 1 := prime_mod_two_eq_one hq (by omega)
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma prime_coprime_thirty {p : ℕ} (hp : p.Prime) (hgt : 5 < p) : Nat.Coprime p 30 := by
  rw [Nat.Coprime]
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd p 30) (Nat.gcd_dvd_left p 30) with h1 | hp30
  · exact h1
  · exfalso
    have hdvd : p ∣ 2 * (3 * 5) := hp30 ▸ Nat.gcd_dvd_right p 30
    rcases hp.dvd_mul.mp hdvd with h2 | h15
    · have := Nat.le_of_dvd (by omega) h2
      omega
    · rcases hp.dvd_mul.mp h15 with h3 | h5
      · have := Nat.le_of_dvd (by omega) h3
        omega
      · have := Nat.le_of_dvd (by omega) h5
        omega

private lemma bound_of_short_successor {p q : ℕ}
    (hbetween : ∀ r : ℕ, p < r → r < q → ¬ r.Prime)
    (hex : ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p) :
    (q - p - 1) ^ 2 ≤ p := by
  obtain ⟨r, hrPrime, hpr, hrbound⟩ := hex
  have hqr : q ≤ r := by
    by_contra! hrq
    exact hbetween r hpr hrq hrPrime
  exact (Nat.pow_le_pow_left (by omega : q - p - 1 ≤ r - p - 1) 2).trans hrbound

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3683851_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 p q hp1e8 hpPrime hqPrime hpq hbetween hrec
  by_cases hp45 : p ≤ 450000000
  · exact bound_of_short_successor hbetween (h1 p hp1e8 hp45 hpPrime)
  · by_cases hp10 : p ≤ 1000000000
    · exact bound_of_short_successor hbetween (h2 p (by omega) hp10 hpPrime)
    · by_cases hp18 : p ≤ 1800000000
      · exact bound_of_short_successor hbetween (h3.1 p (by omega) hp18 hpPrime)
      · obtain ⟨a, b, ha127, hb18, haPrime, hbPrime, hab292, habBetween⟩ := h3.2
        have hgt292 : 292 < q - p := by
          have hlt := hrec a b ha127 (by omega) haPrime hbPrime (by omega) habBetween
          omega
        have heven : 2 ∣ q - p := even_sub_of_primes hpPrime hqPrime (by omega) hpq
        have hge294 : 294 ≤ q - p := by
          obtain ⟨m, hm⟩ := heven
          omega
        exact h4 p q (by omega) hpPrime hqPrime
          (prime_coprime_thirty hpPrime (by omega))
          (prime_coprime_thirty hqPrime (by omega))
          heven hge294 hbetween hrec

end OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1
