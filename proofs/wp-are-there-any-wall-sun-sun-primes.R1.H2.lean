import OMAReductions.R_wp_are_there_any_wall_sun_sun_primes_R1
import Mathlib

/-!
# Lifting lemma for Fibonacci divisibility (`wp-are-there-any-wall-sun-sun-primes.R1.H2`)

Proves that for all natural numbers `p` and `n`, if `p ∣ Nat.fib n`, then
`p ^ 2 ∣ Nat.fib (p * n)`.

For `n = r + 1` we prove by induction on `m` the simultaneous congruences
`Nat.fib (m * (r + 1) + 1) ≡ Nat.fib r ^ m [MOD Nat.fib (r + 1)]` and
`Nat.fib (m * (r + 1)) ≡ m * Nat.fib r ^ (m - 1) * Nat.fib (r + 1) [MOD Nat.fib (r + 1) ^ 2]`.
Substituting `m = p` yields `p ^ 2 ∣ Nat.fib (p * n)` whenever `p ∣ Nat.fib n`.
-/

namespace OMA.P_wp_are_there_any_wall_sun_sun_primes_R1_H2

private lemma fib_add_succ (a r : ℕ) :
    Nat.fib (a + (r + 1)) = Nat.fib a * Nat.fib r + Nat.fib (a + 1) * Nat.fib (r + 1) := by
  have h := Nat.fib_add a r
  simpa [Nat.add_assoc] using h

private lemma fib_mul_modEq (r : ℕ) :
    ∀ m : ℕ,
      Nat.fib (m * (r + 1) + 1) ≡ Nat.fib r ^ m [MOD Nat.fib (r + 1)] ∧
      Nat.fib (m * (r + 1)) ≡ m * Nat.fib r ^ (m - 1) * Nat.fib (r + 1) [MOD Nat.fib (r + 1) ^ 2]
  | 0 => by
    simp [Nat.ModEq]
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := fib_mul_modEq r m
    have hstep1 : Nat.fib ((m + 1) * (r + 1) + 1) =
        Nat.fib (m * (r + 1)) * Nat.fib (r + 1) +
        Nat.fib (m * (r + 1) + 1) * Nat.fib (r + 2) := by
      have h := fib_add_succ (m * (r + 1)) (r + 1)
      have heq : (m + 1) * (r + 1) + 1 = m * (r + 1) + (r + 1 + 1) := by ring
      rw [heq, h]
    have hstep0 : Nat.fib ((m + 1) * (r + 1)) =
        Nat.fib (m * (r + 1)) * Nat.fib r +
        Nat.fib (m * (r + 1) + 1) * Nat.fib (r + 1) := by
      have h := fib_add_succ (m * (r + 1)) r
      have heq : (m + 1) * (r + 1) = m * (r + 1) + (r + 1) := by ring
      rw [heq, h]
    constructor
    · rw [hstep1]
      have hterm1 : Nat.fib (m * (r + 1)) * Nat.fib (r + 1) ≡ 0 [MOD Nat.fib (r + 1)] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact dvd_mul_left _ _
      have hfib2 : Nat.fib (r + 2) ≡ Nat.fib r [MOD Nat.fib (r + 1)] := by
        rw [Nat.fib_add_two]
        have h0 : Nat.fib (r + 1) ≡ 0 [MOD Nat.fib (r + 1)] :=
          Nat.modEq_zero_iff_dvd.mpr dvd_rfl
        have h1 := h0.add_left (Nat.fib r)
        rwa [Nat.add_zero] at h1
      have hterm2 : Nat.fib (m * (r + 1) + 1) * Nat.fib (r + 2) ≡
          Nat.fib r ^ m * Nat.fib r [MOD Nat.fib (r + 1)] := ih1.mul hfib2
      have hsum := hterm1.add hterm2
      simpa [Nat.zero_add, pow_succ] using hsum
    · rw [hstep0]
      have hterm2 : Nat.fib (m * (r + 1) + 1) * Nat.fib (r + 1) ≡
          Nat.fib r ^ m * Nat.fib (r + 1) [MOD Nat.fib (r + 1) ^ 2] := by
        rw [sq]
        exact ih1.mul_right' (Nat.fib (r + 1))
      cases m with
      | zero =>
        simp [Nat.ModEq]
      | succ k =>
        have hterm1 : Nat.fib ((k + 1) * (r + 1)) * Nat.fib r ≡
            ((k + 1) * Nat.fib r ^ k * Nat.fib (r + 1)) * Nat.fib r [MOD Nat.fib (r + 1) ^ 2] := by
          simpa [Nat.add_sub_cancel] using ih2.mul_right (Nat.fib r)
        have hsum := hterm1.add hterm2
        have hrhs : ((k + 1) * Nat.fib r ^ k * Nat.fib (r + 1)) * Nat.fib r +
            Nat.fib r ^ (k + 1) * Nat.fib (r + 1) =
            (k + 1 + 1) * Nat.fib r ^ (k + 1 + 1 - 1) * Nat.fib (r + 1) := by
          simp only [Nat.add_sub_cancel]
          ring
        rwa [hrhs] at hsum

end OMA.P_wp_are_there_any_wall_sun_sun_primes_R1_H2

theorem OMA.solution : OMA.R_wp_are_there_any_wall_sun_sun_primes_R1.H2 := by
  intro p n hpn
  cases n with
  | zero =>
    simp
  | succ r =>
    have hmod := (OMA.P_wp_are_there_any_wall_sun_sun_primes_R1_H2.fib_mul_modEq r p).2
    have hmodp : Nat.fib (p * (r + 1)) ≡
        p * Nat.fib r ^ (p - 1) * Nat.fib (r + 1) [MOD p ^ 2] :=
      hmod.of_dvd (pow_dvd_pow_of_dvd hpn 2)
    have hrhs : p ^ 2 ∣ p * Nat.fib r ^ (p - 1) * Nat.fib (r + 1) := by
      rcases hpn with ⟨q, hq⟩
      refine ⟨Nat.fib r ^ (p - 1) * q, ?_⟩
      rw [hq]
      ring
    exact (Nat.dvd_iff_mod_eq_zero.mpr (by
      rw [hmodp, Nat.dvd_iff_mod_eq_zero.mp hrhs]))
