import OMAReductions.R_oeis_a002620_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
Right half of Oppermann's conjecture. Positive von Mangoldt mass supplies a
prime power in the open interval. An even exponent would put a square strictly
between consecutive squares. This leaves only primes and odd proper powers.

Credit: @accorneroluca
-/

namespace OMA.R_oeis_a002620_R1_H2_R2

private lemma no_square (m a : ℕ) (hl : m * m + m < a ^ 2)
    (hu : a ^ 2 < (m + 1) * (m + 1)) : False := by
  rw [pow_two] at hl hu
  by_cases h : a ≤ m
  · have := Nat.mul_le_mul h h
    omega
  · have h' : m + 1 ≤ a := by omega
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul h' h')) hu

/-- Positive von Mangoldt mass in each right half-interval. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m →
  0 < ∑ n ∈ Finset.Ioo (m * m + m) ((m + 1) * (m + 1)), ArithmeticFunction.vonMangoldt n

/-- An interval containing an odd proper prime power also contains a prime. -/
def H2 : Prop := ∀ m p j : ℕ, 1 ≤ m → p.Prime →
  m * m + m < p ^ (2 * j + 3) → p ^ (2 * j + 3) < (m + 1) * (m + 1) →
  ∃ r : ℕ, r.Prime ∧ m * m + m < r ∧ r < (m + 1) * (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a002620_R1.H2 := by
  intro mass odd_power m hm
  obtain ⟨n, hn, hpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)).mp (mass m hm)
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_pos_iff.mp hpos)
  obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hn
  by_cases h_one : k = 1
  · subst k
    exact ⟨p, hp, by simpa using hl, by simpa using hu⟩
  by_cases h_even : k % 2 = 0
  · have h_pow : p ^ k = (p ^ (k / 2)) ^ 2 := by
      rw [← pow_mul, show k / 2 * 2 = k by omega]
    rw [h_pow] at hl hu
    exact (no_square m (p ^ (k / 2)) hl hu).elim
  · have h_exp : 2 * ((k - 3) / 2) + 3 = k := by omega
    apply odd_power m p ((k - 3) / 2) hm hp
    · simpa only [h_exp] using hl
    · simpa only [h_exp] using hu

end OMA.R_oeis_a002620_R1_H2_R2
