import OMAReductions.R_wp_agrawal_s_conjecture_R1
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Reduction of `wp-agrawal-s-conjecture.R1.H3`

`H3` is the prime-modulus core of Agrawal's conjecture: with `q = n.minFac`, the divisibility
`(X^p - 1)^q ∣ (X - 1)^n - (X^n - 1)` in `(ZMod n)[X]` (plus the base-`p` Fermat/Wieferich
obstructions and the sharp degree bounds) must force `p ∣ n^2 - 1`.

This file splits the step along the two axes on which the available arguments differ.

* `main` disposes of `Even n` outright: the divisibility in `(ZMod n)[X]` survives reduction
  to `(ZMod m)[X]` for any prime-power divisor `m > 2` of `n`, and there the identity
  `(u - 1)^n = u^n - 1` evaluated at a `p`-th root of unity `u` and at `u^{-1}` forces the
  coefficient `2` to vanish mod `m`, which is impossible. Hence `n` is odd. (This is the same
  argument that eliminates the even case of `AgrawalConjecture.agrawal_conjecture.R1.H1`.)

* For odd `n` the two remaining regimes are genuinely different. When `n` is not a prime power,
  `f = (X - 1)^n - X^n + 1` has a coefficient that is a unit modulo every prime factor of `n`
  (the binomial `C(n, q)` is not divisible by `n`), so the analysis happens modulo several
  distinct primes at once. When `n = q^a` is a prime power, `f ≡ g_a(X)^q (mod q)` with
  `g_1 = 0`, so the condition is vacuous modulo `q` and all information is `q`-adic, i.e. it
  must come from the Wieferich hypothesis modulo `q^2` (the content of `H2`).
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R1

private theorem reciprocal_odd {n p m : ℕ} (hm : 2 < m)
    (hp : p.Prime) (hc : n.Coprime p)
    (h : (X ^ p - 1 : Polynomial (ZMod m)) ∣
      (X - 1) ^ n - (X ^ n - 1)) : Odd n := by
  let R := AddMonoidAlgebra (ZMod m) (ZMod p)
  let a : R := AddMonoidAlgebra.single 1 1
  let b : R := AddMonoidAlgebra.single (-1) 1
  have ab : a * b = 1 := by
    change AddMonoidAlgebra.single (1 : ZMod p) (1 : ZMod m) *
      AddMonoidAlgebra.single (-1 : ZMod p) (1 : ZMod m) = 1
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rfl
  have ap : a ^ p = 1 := by
    change AddMonoidAlgebra.single (1 : ZMod p) (1 : ZMod m) ^ p = 1
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have bp : b ^ p = 1 := by
    change AddMonoidAlgebra.single (-1 : ZMod p) (1 : ZMod m) ^ p = 1
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have eval (u : R) (hu : u ^ p = 1) : (u - 1) ^ n = u ^ n - 1 := by
    have hv := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
      (algebraMap (ZMod m) R) u h (by simp [Polynomial.eval₂_pow, hu])
    simpa [Polynomial.eval₂_pow, sub_eq_zero] using hv
  apply Nat.not_even_iff_odd.mp
  intro he
  have hx : a * (b - 1) = -(a - 1) := by rw [mul_sub, ab, mul_one, neg_sub]
  have habn : a ^ n * b ^ n = 1 := by rw [← mul_pow, ab, one_pow]
  have hrecip : a ^ n - 1 = 1 - a ^ n := calc
    a ^ n - 1 = (a - 1) ^ n := (eval a ap).symm
    _ = (-(a - 1)) ^ n := (he.neg_pow _).symm
    _ = a ^ n * (b - 1) ^ n := by rw [← hx, mul_pow]
    _ = 1 - a ^ n := by rw [eval b bp, mul_sub, habn, mul_one]
  have hn_cast : (n : ZMod p) ≠ 0 := by
    intro hz
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff n p).mp hz) (dvd_refl p)
    rw [hc.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hcoeff : (a ^ n).coeff 0 = 0 := by
    change (AddMonoidAlgebra.single (1 : ZMod p) (1 : ZMod m) ^ n).coeff 0 = 0
    rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single]
    simp [Ne.symm hn_cast]
  have hdouble : a ^ n + a ^ n = (1 : R) + 1 := by linear_combination hrecip
  have htwo := congrArg (fun z : R => z.coeff 0) hdouble
  change ((a^n + a^n) : AddMonoidAlgebra (ZMod m) (ZMod p)).coeff 0 =
    ((1 : AddMonoidAlgebra (ZMod m) (ZMod p)) + 1).coeff 0 at htwo
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add] at htwo
  simp only [Finsupp.add_apply, hcoeff, AddMonoidAlgebra.coeff_one_zero, zero_add,
    one_add_one_eq_two] at htwo
  have hzero : (2 : ZMod m) = 0 := htwo.symm
  have hle := Nat.le_of_dvd (by decide : (0 : ℕ) < 2)
    ((ZMod.natCast_eq_zero_iff 2 m).mp hzero)
  omega

/-- An even composite `n > 1` has a prime-power divisor `m > 2`. -/
private lemma prime_power_divisor {n : ℕ} (_hn : 1 < n) (hnp : ¬ n.Prime) (hev : Even n) :
    ∃ m : ℕ, IsPrimePow m ∧ m ∣ n ∧ 2 < m := by
  have hn2 : n ≠ 2 := fun h => hnp (h ▸ Nat.prime_two)
  by_cases h4 : 4 ∣ n
  · exact ⟨4, (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩,
      h4, by decide⟩
  obtain ⟨k, hk⟩ := hev
  have hnot : ¬ 2 ∣ k := by
    rintro ⟨d, hd⟩
    exact h4 ⟨d, by omega⟩
  have hl : k ≠ 1 := by omega
  have prime : k.minFac.Prime := Nat.minFac_prime hl
  have gt : 2 < k.minFac := by
    have low := prime.two_le
    by_contra! hle
    have e : k.minFac = 2 := by omega
    exact hnot (e ▸ Nat.minFac_dvd k)
  have divides : k.minFac ∣ n := by
    rw [hk]
    exact dvd_add (Nat.minFac_dvd k) (Nat.minFac_dvd k)
  exact ⟨k.minFac, (isPrimePow_nat_iff _).mpr
    ⟨k.minFac, 1, prime, Nat.one_pos, pow_one _⟩, divides, gt⟩

/-- The divisibility hypothesis of `H3` is inconsistent with `n` even: reduced modulo a
prime-power divisor `m > 2` of `n` it makes `n` odd. -/
private lemma not_even_of_div {n p : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime)
    (hp : p.Prime) (hc : n.Coprime p)
    (h : ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1)) :
    ¬ Even n := by
  intro hev
  obtain ⟨m, _, hmn, hg⟩ := prime_power_divisor hn hnp hev
  have hq : n.minFac ≠ 0 := ((Nat.minFac_prime (by omega : n ≠ 1)).ne_zero)
  have hdiv : (X ^ p - 1 : Polynomial (ZMod m)) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    have h1 := (dvd_pow_self (X ^ p - 1 : Polynomial (ZMod n)) hq).trans h
    simpa using Polynomial.map_dvd (ZMod.castHom hmn (ZMod m)) h1
  exact (Nat.not_even_iff_odd.mpr (reciprocal_odd hg hp hc hdiv)) hev

/-- Odd `n` which is not a prime power: the binomial coefficient `C(n, q)` is a unit modulo
every prime factor of `n`, so several distinct prime moduli have to be controlled at once. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 < n → ¬ n.Prime → Odd n → p.Prime → 5 ≤ p → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (Odd n → (p + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p < n.minFac) →
    ¬ IsPrimePow n →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ∣ n ^ 2 - 1

/-- Odd prime power `n = q^a`: the condition is vacuous modulo `q`, so the deduction has to run
through the `q`-adic data modulo `q^2`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1 < n → ¬ n.Prime → Odd n → p.Prime → 5 ≤ p → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (Odd n → (p + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p < n.minFac) →
    IsPrimePow n →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1.H3 := by
  intro h1 h2 n p hn hnp hp hp5 hc hr1 hr2 hpp hfer hwie hmult
  by_cases hodd : Odd n
  · by_cases hip : IsPrimePow n
    · exact h2 n p hn hnp hodd hp hp5 hc hr1 hr2 hpp hip hfer hwie hmult
    · exact h1 n p hn hnp hodd hp hp5 hc hr1 hr2 hpp hip hfer hwie hmult
  · exact absurd (Nat.not_odd_iff_even.mp hodd)
      (not_even_of_div hn hnp hp hc hmult)

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R1
