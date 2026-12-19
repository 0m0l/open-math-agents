import OMAReductions.R_oeis_a067843_R1

-- Reduction oeis-a067843.R1.H1.R1 of step oeis-a067843.R1.H1
-- Credit: @MarvinRem

/-!
# Step H1 of A067843: the structure of a counterexample
Credit: @MarvinRem

Step H1 says that there is no prime `q` with `q % 4 = 3` and `phi(2q - 3) + 3 = q`.
The case `q = 3` is immediate. For a prime `q ≥ 7`, put `N = 2q - 3`, so the equation
reads `N = 2 phi(N) + 3`. This file proves that such an `N` must satisfy:
* `N` is coprime to `6`: it is odd, and `3 ∣ N` would give `3 ∣ 2q`, so `q = 3`;
* `N` is squarefree: `p ^ 2 ∣ N` gives `p ∣ phi(N)`, hence `p ∣ N - 2 phi(N) = 3`;
* every prime factor `p` of `N` satisfies `p % 3 = 2`: if `p % 3 = 1` then
  `3 ∣ p - 1 ∣ phi(N)`, hence `3 ∣ N`.

What is left is a Lehmer-type equation `N = 2 phi(N) + 3` over squarefree `N` built
from primes `≡ 2 (mod 3)`. Its known solutions (`195 = 3 * 5 * 13`, `5187 = 3 * 7 * 13 * 19`)
all contain the prime `3`, which is excluded here. It is split by the number of prime factors:
* `H1`: fewer than `33` prime factors. This should be provable: `phi(N) / N` is the product of
  `1 - 1/p` over the prime factors, the equation forces it below `1/2`, and over the `32`
  smallest primes `≡ 2 (mod 3)` (from `5` to `293`) that product is still `> 1/2`.
* `H2`: at least `33` prime factors (then `N > 10 ^ 66`). This is the open core.
-/

namespace OMA.R_oeis_a067843_R1_H1_R1

/-- No squarefree `N` coprime to `6`, with every prime factor `≡ 2 (mod 3)` and fewer than
`33` prime factors, satisfies `N = 2 phi(N) + 3`. -/
def H1 : Prop :=
  ∀ N : ℕ, Squarefree N → Nat.Coprime N 6 → (∀ p ∈ N.primeFactors, p % 3 = 2) →
    N.primeFactors.card < 33 → N ≠ 2 * Nat.totient N + 3

/-- No squarefree `N` coprime to `6`, with every prime factor `≡ 2 (mod 3)` and at least
`33` prime factors, satisfies `N = 2 phi(N) + 3`. -/
def H2 : Prop :=
  ∀ N : ℕ, Squarefree N → Nat.Coprime N 6 → (∀ p ∈ N.primeFactors, p % 3 = 2) →
    33 ≤ N.primeFactors.card → N ≠ 2 * Nat.totient N + 3

/-- A common divisor of `N` and `phi(N)` divides `3` when `N = 2 phi(N) + 3`. -/
lemma dvd_three_of_dvd {N p : ℕ} (hN : N = 2 * Nat.totient N + 3) (hpN : p ∣ N)
    (hpt : p ∣ Nat.totient N) : p ∣ 3 := by
  have h2 : p ∣ 2 * Nat.totient N := Dvd.dvd.mul_left hpt 2
  rw [hN] at hpN
  exact (Nat.dvd_add_right h2).mp hpN

/-- The structure forced by `N = 2 phi(N) + 3` for odd `N` not divisible by `3`. -/
lemma structure_of_eq {N : ℕ} (hN : N = 2 * Nat.totient N + 3) (h3 : ¬ 3 ∣ N)
    (h2 : ¬ 2 ∣ N) :
    Squarefree N ∧ Nat.Coprime N 6 ∧ (∀ p ∈ N.primeFactors, p % 3 = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp' : p.Prime := hp
    have hsq : p ^ 2 ∣ N := by rw [pow_two]; exact hpp
    have ht : Nat.totient (p ^ 2) ∣ Nat.totient N := Nat.totient_dvd_of_dvd hsq
    rw [Nat.totient_prime_pow hp' (by norm_num)] at ht
    have hpt : p ∣ Nat.totient N :=
      (Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) (p - 1)).trans ht
    have hpN : p ∣ N := (dvd_mul_right p p).trans hpp
    have hp3 : p ∣ 3 := dvd_three_of_dvd hN hpN hpt
    have hpeq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp hp3
    exact h3 (hpeq ▸ hpN)
  · have c2 : Nat.Coprime N 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact h2
    have c3 : Nat.Coprime N 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      exact h3
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6]
    exact Nat.Coprime.mul_right c2 c3
  · intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hne3 : p ≠ 3 := fun h => h3 (h ▸ hpN)
    have hmod0 : p % 3 ≠ 0 := by
      intro h
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp h3p).symm
    have hmod1 : p % 3 ≠ 1 := by
      intro h
      have hp1 : 1 ≤ p := hp'.one_lt.le
      have h31 : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have ht : Nat.totient p ∣ Nat.totient N := Nat.totient_dvd_of_dvd hpN
      rw [Nat.totient_prime hp'] at ht
      have h3t : 3 ∣ Nat.totient N := h31.trans ht
      have h3N : 3 ∣ N := by
        rw [hN]
        exact Nat.dvd_add (Dvd.dvd.mul_left h3t 2) (dvd_refl 3)
      exact h3 h3N
    omega

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1.H1 := by
  intro hH1 hH2 q hq hq4 h
  have hq2 : 2 ≤ q := hq.two_le
  by_cases hq3 : q = 3
  · subst hq3
    have h0 : Nat.totient (2 * 3 - 3) = 0 := by omega
    rw [Nat.totient_eq_zero] at h0
    omega
  have hq7 : 7 ≤ q := by omega
  have hN : 2 * q - 3 = 2 * Nat.totient (2 * q - 3) + 3 := by omega
  have h2 : ¬ 2 ∣ 2 * q - 3 := by omega
  have h3 : ¬ 3 ∣ 2 * q - 3 := by
    intro hd
    have h2q : 3 ∣ 2 * q := by
      have he : 2 * q = (2 * q - 3) + 3 := by omega
      rw [he]
      exact Nat.dvd_add hd (dvd_refl 3)
    have h3q : 3 ∣ q := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h2q
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
  obtain ⟨hsq, hcop, hmod⟩ := structure_of_eq hN h3 h2
  by_cases hc : (2 * q - 3).primeFactors.card < 33
  · exact hH1 (2 * q - 3) hsq hcop hmod hc hN
  · exact hH2 (2 * q - 3) hsq hcop hmod (by omega) hN

end OMA.R_oeis_a067843_R1_H1_R1
