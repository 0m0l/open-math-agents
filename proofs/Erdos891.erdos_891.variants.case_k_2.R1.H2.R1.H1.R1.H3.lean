import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1
import Mathlib

/-! Erdős 891. Residue restrictions from 7, 11 and 5. -/
-- Credit: @pankajarm

open Finset Filter
open scoped ArithmeticFunction.omega

/-- A residue class of exponents supplies a fixed proper divisor. -/
private theorem progression_factor {p c x n r d k : ℕ}
    (he : n = r + d * k) (hperiod : x ^ d ≡ 1 [MOD p])
    (hstart : c * x ^ r ≡ 1 [MOD p]) (hp : 2 ≤ p) (hlt : p < c * x ^ n - 1) :
    ¬ (c * x ^ n - 1).Prime := by
  have h : c * x ^ n ≡ 1 [MOD p] := by
    rw [he, pow_add, pow_mul, ← mul_assoc]
    simpa only [one_pow, mul_one] using hstart.mul (hperiod.pow k)
  exact Nat.not_prime_of_dvd_of_lt h.symm.dvd' hp hlt

theorem forbidden_residues :
    (∀ b : ℕ, 9 ≤ b → b.Prime → (2 * 3^(b-1) - 1).Prime → b % 6 = 1) ∧
    (∀ a : ℕ, 9 ≤ a → a.Prime → (3 * 2^(a-1) - 1).Prime → a % 10 ≠ 3) ∧
    (∀ a : ℕ, 9 ≤ a → a.Prime → (3 * 2^(a-2) - 1).Prime → a % 4 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hprime h
    have h₂ : ¬ 2 ∣ b := fun t => Nat.not_prime_of_dvd_of_lt t (by decide) (by omega) hprime
    have h₃ : ¬ 3 ∣ b := fun t => Nat.not_prime_of_dvd_of_lt t (by decide) (by omega) hprime
    by_contra hbad
    have h₅ : b % 6 = 5 := by
      have r : b % 6 < 6 := Nat.mod_lt _ (by decide)
      interval_cases hm : b % 6 <;> omega
    have he : b - 1 = 4 + 6 * (b / 6) := by omega
    have hpow : 3 ^ 2 ≤ (3 : ℕ) ^ (b-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact progression_factor (p := 7) (c := 2) (x := 3) he (by decide) (by decide)
      (by decide) (by omega) h
  · intro a ha _ h hbad
    have he : a - 1 = 2 + 10 * (a / 10) := by omega
    have hpow : 2 ^ 3 ≤ (2 : ℕ) ^ (a-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact progression_factor (p := 11) (c := 3) (x := 2) he (by decide) (by decide)
      (by decide) (by omega) h
  · intro a ha hprime h
    have h₂ : ¬ 2 ∣ a := fun t => Nat.not_prime_of_dvd_of_lt t (by decide) (by omega) hprime
    by_contra hbad
    have he : a - 2 = 1 + 4 * (a / 4) := by omega
    have hpow : 2 ^ 2 ≤ (2 : ℕ) ^ (a-2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact progression_factor (p := 5) (c := 3) (x := 2) he (by decide) (by decide)
      (by decide) (by omega) h

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1.H3 :=
  forbidden_residues
