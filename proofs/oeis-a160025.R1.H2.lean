import OMAReductions.R_oeis_a160025_R1
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

-- Admissibility for OEIS A160025, reduction R1 by @hafidh561.
-- Credit: @alan008

open Polynomial

theorem OMA.solution : OMA.R_oeis_a160025_R1.H2 := by
  have hm := monic_X_pow_add_C (28642 : ℤ) (n := 4) (by decide)
  have hd := degree_X_pow_add_C (n := 4) (by decide) (28642 : ℤ)
  refine ⟨⟨by rw [hd]; norm_num, ?_, by rw [hm.leadingCoeff]; decide⟩, ?_⟩
  · -- The constant coefficient is twice an odd integer.
    refine irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two)
      ?_ ?_ (by rw [hd]; norm_num) ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro n hn
      have h : n ≠ 4 := by
        rintro rfl
        rw [hd] at hn
        exact lt_irrefl _ hn
      rw [Ideal.mem_span_singleton, coeff_add, coeff_X_pow, if_neg h, zero_add, coeff_C]
      split <;> decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_add, coeff_X_pow, coeff_C]
      decide
  · -- The products n * (n^4 + 28642) at n = 1 and n = 2 are coprime.
    intro p hp
    have avoid : ∀ n : ℕ, ¬ p ∣ n * (n ^ 4 + 28642) →
        ¬ (p : ℤ) ∣ (n : ℤ) ∧ ¬ (p : ℤ) ∣ ((n : ℤ) ^ 4 + 28642) := by
      intro n h
      exact ⟨fun d => h (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp d) _),
        fun d => h (dvd_mul_of_dvd_right (by exact_mod_cast d) _)⟩
    by_cases h : p ∣ 1 * (1 ^ 4 + 28642)
    · refine ⟨2, avoid 2 fun h' => hp.not_dvd_one ?_⟩
      exact (show Nat.gcd (1 * (1 ^ 4 + 28642)) (2 * (2 ^ 4 + 28642)) = 1 by decide) ▸
        Nat.dvd_gcd h h'
    · exact ⟨1, avoid 1 h⟩
