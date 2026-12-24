import OMAReductions.R_Erdos1052_erdos_1052_R40
import Mathlib

-- Step Erdos1052.erdos_1052.R40.H1: the Sophie Germain factorization of 1 + 4 x ^ 4 into coprime
-- factors whose prime divisors are 1 (mod 4), and two distinct such primes dividing n when
-- v_2(n) = 2 (mod 4).
-- Credit: @faddat

/-!
`1 + 4 x ^ 4 = (2 x ^ 2 - 2 x + 1)(2 x ^ 2 + 2 x + 1)`. Both factors are odd and a common prime divides
their difference `4 x`, hence `x`, hence 1. A prime dividing `1 + (2 x ^ 2) ^ 2` is odd and has `-1` as a
square, so it is `1 (mod 4)`. For `v_2(n) = 4 j + 2`, `1 + 2 ^ v_2(n) = 1 + 4 (2 ^ j) ^ 4` divides `2 n`.
-/

namespace OMA.E1052R40H1

theorem hle (x : ℕ) : 2 * x ≤ 2 * x ^ 2 + 1 := by
  have := Nat.le_self_pow two_ne_zero x; omega

theorem germain (x : ℕ) : 1 + 4 * x ^ 4 = ((2 * x ^ 2 + 1) - 2 * x) * (2 * x ^ 2 + 2 * x + 1) := by
  have h := hle x
  zify [h]
  ring

theorem odd_of (x : ℕ) : (1 + 4 * x ^ 4) % 2 = 1 := by omega

theorem mod4 (x r : ℕ) (hr : r.Prime) (hd : r ∣ 1 + 4 * x ^ 4) : r % 4 = 1 := by
  haveI := Fact.mk hr
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have h0 : ((1 + 4 * x ^ 4 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hx : (2 * (x : ZMod r) ^ 2) ^ 2 = -1 := by linear_combination h0
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hx
  have ho : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

theorem cop (x : ℕ) : Nat.Coprime ((2 * x ^ 2 + 1) - 2 * x) (2 * x ^ 2 + 2 * x + 1) := by
  have h := hle x
  apply Nat.coprime_of_dvd
  intro r hr h1 h2
  have hodd : ¬ 2 ∣ 2 * x ^ 2 + 2 * x + 1 := by omega
  have hr2 : r ≠ 2 := by rintro rfl; exact hodd h2
  have h3 : r ∣ (2 * x ^ 2 + 2 * x + 1) - ((2 * x ^ 2 + 1) - 2 * x) := Nat.dvd_sub h2 h1
  rw [show (2 * x ^ 2 + 2 * x + 1) - ((2 * x ^ 2 + 1) - 2 * x) = 4 * x by omega] at h3
  have hcop : Nat.Coprime r 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
  have hx : r ∣ x := hcop.dvd_of_dvd_mul_left h3
  have h4 : r ∣ 2 * x ^ 2 + 2 * x := Nat.dvd_add (Dvd.dvd.mul_left (dvd_pow hx two_ne_zero) 2)
    (Dvd.dvd.mul_left hx 2)
  have h5 : r ∣ 1 := (Nat.dvd_add_right h4).mp h2
  exact hr.one_lt.ne' (Nat.dvd_one.mp h5)

theorem two_primes (x : ℕ) (hx : 2 ≤ x) : ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≠ r₂ ∧
    r₁ ∣ (2 * x ^ 2 + 1) - 2 * x ∧ r₂ ∣ 2 * x ^ 2 + 2 * x + 1 ∧ r₁ % 4 = 1 ∧ r₂ % 4 = 1 := by
  have h := hle x
  have hsq : 2 * x ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right x hx
  obtain ⟨r₁, hr₁, hd₁⟩ := Nat.exists_prime_and_dvd (by omega : (2 * x ^ 2 + 1) - 2 * x ≠ 1)
  obtain ⟨r₂, hr₂, hd₂⟩ := Nat.exists_prime_and_dvd (by omega : 2 * x ^ 2 + 2 * x + 1 ≠ 1)
  have hg := germain x
  refine ⟨r₁, r₂, hr₁, hr₂, ?_, hd₁, hd₂, mod4 x r₁ hr₁ ?_, mod4 x r₂ hr₂ ?_⟩
  · rintro rfl
    have := Nat.dvd_gcd hd₁ hd₂
    rw [Nat.Coprime.gcd_eq_one (cop x)] at this
    exact hr₁.one_lt.ne' (Nat.dvd_one.mp this)
  · rw [hg]; exact hd₁.mul_right _
  · rw [hg]; exact hd₂.mul_left _

end OMA.E1052R40H1

open OMA.E1052R40H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R40.H1 := by
  refine ⟨fun x _ => ⟨germain x, cop x, fun r hr hd => mod4 x r hr hd, two_primes x⟩, ?_⟩
  intro n hn ha hsig hmod
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  obtain ⟨j, hj⟩ : ∃ j, n.factorization 2 = 4 * j + 2 := ⟨n.factorization 2 / 4, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hx : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have hpow : 1 + 2 ^ n.factorization 2 = 1 + 4 * (2 ^ j) ^ 4 := by
    rw [hj]; ring
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hsig]; exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  obtain ⟨r₁, r₂, hr₁, hr₂, hne, hd₁, hd₂, h₁, h₂⟩ := two_primes (2 ^ j) hx
  have hprod : r₁ * r₂ ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hpow, germain]; exact Nat.mul_dvd_mul hd₁ hd₂
  have mem : ∀ r : ℕ, r.Prime → r % 4 = 1 → r ∣ 1 + 2 ^ n.factorization 2 → r ∈ n.primeFactors := by
    intro r hr hr4 hrd
    have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
    exact Nat.mem_primeFactors.mpr ⟨hr, hcop.dvd_of_dvd_mul_left (hrd.trans hdvd), hn.ne'⟩
  exact ⟨r₁, mem r₁ hr₁ h₁ ((Dvd.intro _ rfl).trans hprod), r₂,
    mem r₂ hr₂ h₂ ((Dvd.intro_left _ rfl).trans hprod), hne, h₁, h₂, hprod⟩
