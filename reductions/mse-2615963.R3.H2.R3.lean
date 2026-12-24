import OMAReductions.R_mse_2615963_R3
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sign split of the signed Giuga-Korselt core.

`H1`: the all-plus case. Every prime factor is of Carmichael-Giuga type, so
`p * (p - 1)` divides `n / p - 1` at every prime `p`. This is the odd
Giuga-conjecture core with the extra condition that `p + 1` never divides `n - 1`.

`H2`: the mixed case. At least one prime factor is of Lucas-Carmichael type.
-/

namespace OMA.R_mse_2615963_R3_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
      (p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) →
    (∃ p ∈ n.primeFactors,
      (p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1)) →
    False

lemma plus_strong {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hpn : p ∣ n)
    (h1 : (p - 1) ∣ (n - 1)) (h2 : Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) :
    p * (p - 1) ∣ n / p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨q, rfl⟩ := hpn
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  have hdiv : p * q / p = q := Nat.mul_div_cancel_left q (by omega)
  rw [hdiv] at h2 ⊢
  -- p ∣ q - 1
  have hA : p ∣ q - 1 := by
    have hz : (p : ℤ) ∣ (q : ℤ) - 1 := (Int.ModEq.dvd h2.symm)
    have hc : (((q - 1 : ℕ)) : ℤ) = (q : ℤ) - 1 := by omega
    rw [← hc] at hz
    exact Int.natCast_dvd_natCast.mp hz
  -- (p - 1) ∣ q - 1
  have hB : (p - 1) ∣ q - 1 := by
    have he : p * q - 1 = (p - 1) * (q - 1) + (q - 1) + (p - 1) := by
      obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
      have hab : (a + 1) * (b + 1) = a * b + b + a + 1 := by ring
      rw [hab]
      simp only [Nat.add_sub_cancel]
      try ring
    rw [he] at h1
    have h3 : (p - 1) ∣ (p - 1) * (q - 1) + (q - 1) :=
      (Nat.dvd_add_left (dvd_refl (p - 1))).mp h1
    exact (Nat.dvd_add_right (dvd_mul_right (p - 1) (q - 1))).mp h3
  have hcop : Nat.Coprime p (p - 1) := by
    rw [Nat.coprime_self_sub_right (by omega)]
    exact Nat.coprime_one_right p
  exact hcop.mul_dvd_of_dvd_of_dvd hA hB

theorem main : H1 → H2 → OMA.R_mse_2615963_R3.H2 := by
  intro h1 h2 n hn hnp hsq hodd hcard hcond
  by_cases hm : ∃ p ∈ n.primeFactors,
      (p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1)
  · exact h2 n hn hnp hsq hodd hcard hcond hm
  · have hplus : ∀ p ∈ n.primeFactors,
        (p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1 := by
      intro p hp
      rcases hcond p hp with h | h
      · exact h
      · exact absurd ⟨p, hp, h⟩ hm
    apply h1 n hn hnp hsq hodd hcard hplus
    intro p hp
    obtain ⟨ha, _, hc⟩ := hplus p hp
    exact plus_strong hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) ha hc

end OMA.R_mse_2615963_R3_H2_R3
