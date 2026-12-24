import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1

def H1 : Prop :=
  ∀ p : ℕ, 1800000000 < p → p ≤ 3020000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H2 : Prop :=
  ∀ p : ℕ, 3020000000 < p → p ≤ 4553000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H3 : Prop :=
  ∀ p : ℕ, 4553000000 < p → p ≤ 6400000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H4 : Prop :=
  ∀ p q : ℕ, 6400000000 < p → p.Prime → q.Prime → q < 2 * p →
    Nat.Coprime p 223092870 → Nat.Coprime q 223092870 →
    2 ∣ q - p → 80002 ≤ q - p →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    (∀ r : ℕ, p < r → r < q → r.minFac.Prime ∧ r.minFac ∣ r ∧ r.minFac ^ 2 ≤ r) →
    (∀ a b : ℕ, 127 ≤ a → a < p → a.Prime → b.Prime → a < b →
      (∀ r : ℕ, a < r → r < b → ¬ r.Prime) → b - a < q - p) →
    (q - p - 1) ^ 2 ≤ p

private lemma bound_of_short_successor {p q : ℕ}
    (hbetween : ∀ r : ℕ, p < r → r < q → ¬ r.Prime)
    (hex : ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p) :
    (q - p - 1) ^ 2 ≤ p := by
  obtain ⟨r, hrPrime, hpr, hrbound⟩ := hex
  have hqr : q ≤ r := by
    by_contra! hrq
    exact hbetween r hpr hrq hrPrime
  exact (Nat.pow_le_pow_left (by omega : q - p - 1 ≤ r - p - 1) 2).trans hrbound

private lemma next_prime_lt_two_mul {p q : ℕ} (hp : 1 < p)
    (hbetween : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) : q < 2 * p := by
  obtain ⟨r, hrPrime, hpr, hr2p⟩ := Nat.bertrand p (by omega)
  have hqr : q ≤ r := by
    by_contra! hrq
    exact hbetween r hpr hrq hrPrime
  have hr_ne : r ≠ 2 * p := by
    intro heq
    have hdvd : 2 ∣ r := ⟨p, heq⟩
    rcases hrPrime.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
  omega

private lemma prime_coprime_of_gt {p m : ℕ} (hp : p.Prime) (hm0 : 0 < m) (hgt : m < p) :
    Nat.Coprime p m := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have := Nat.le_of_dvd hm0 hdvd
  omega

private lemma composite_minFac_bounds {p q : ℕ} (hp : 1 < p)
    (hbetween : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) :
    ∀ r : ℕ, p < r → r < q → r.minFac.Prime ∧ r.minFac ∣ r ∧ r.minFac ^ 2 ≤ r := by
  intro r hpr hrq
  have hnot : ¬ r.Prime := hbetween r hpr hrq
  exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd r, Nat.minFac_sq_le_self (by omega) hnot⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 p q hp18 hpPrime hqPrime _ _ heven hge294 hbetween hrec
  by_cases hp302 : p ≤ 3020000000
  · exact bound_of_short_successor hbetween (h1 p hp18 hp302 hpPrime)
  · by_cases hp455 : p ≤ 4553000000
    · exact bound_of_short_successor hbetween (h2 p (by omega) hp455 hpPrime)
    · by_cases hp640 : p ≤ 6400000000
      · exact bound_of_short_successor hbetween (h3 p (by omega) hp640 hpPrime)
      · by_cases hsmall : q - p ≤ 80001
        · have hsub : q - p - 1 ≤ 80000 := by omega
          calc
            (q - p - 1) ^ 2 ≤ 80000 ^ 2 := Nat.pow_le_pow_left hsub 2
            _ ≤ p := by omega
        · have hge80002 : 80002 ≤ q - p := by
            obtain ⟨m, hm⟩ := heven
            omega
          exact h4 p q (by omega) hpPrime hqPrime
            (next_prime_lt_two_mul (by omega) hbetween)
            (prime_coprime_of_gt hpPrime (by omega) (by omega))
            (prime_coprime_of_gt hqPrime (by omega) (by omega))
            heven hge80002 hbetween
            (composite_minFac_bounds (by omega) hbetween)
            hrec

end OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1
