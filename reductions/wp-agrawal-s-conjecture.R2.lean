import OMAStatements.S_wp_agrawal_s_conjecture
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Agrawal's conjecture: the even case (and everything but odd composites)

Agrawal's conjecture states: for coprime positive `n`, `r`, if
`(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)` then `n` is prime or `n^2 ≡ 1 (mod r)`.

This file records a reduction of the statement by the parity of `n`. `main` **proves** the
conjecture outright for every `n` that is `1`, prime, or even composite, for *all* `r`:

* `n = 1` is immediate (everything is congruent modulo `r`).
* `n` prime satisfies the left disjunct.
* `n` even and composite makes the hypothesis **false**. Pick a prime `p ∣ r`; then
  `X^p - 1 ∣ X^r - 1 ∣ F` where `F = (X - 1)^n - (X^n - 1)`, and working modulo a
  prime-power divisor `m > 2` of `n` and evaluating at a `p`-th root of unity `u` and at
  `u⁻¹` gives `a^n + a^n = 1 + 1`, whose `coeff 0` reads `(2 : ZMod m) = 0`,
  contradicting `2 < m`. Hence `n` is odd.

So only odd composite `n` remain, split by whether `n` is a prime power:

* `H1` — `n` an odd prime power: if `n = q^a` then the congruence is vacuous modulo `q`
  (`(X-1)^{q^a} ≡ X^{q^a} - 1 (mod q)`), so all information is carried by the
  `q^2`-adic Wieferich conditions, and the relevant modulus is the single prime `n.minFac`.
* `H2` — `n` odd with at least two distinct prime factors: several prime moduli must be
  controlled simultaneously, and the size bound `(p + 1) * n.minFac ≤ n` has to be
  combined across all of them.

Credit: statement by @sntntHb; the reciprocal-root argument is adapted from the merged
proof of `AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H1`.
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R2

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


/-- **Even `n` are excluded, for every `r > 1`.**  A prime `p ∣ r` gives `X ^ p - 1 ∣ X ^ r - 1`
and hence `X ^ p - 1 ∣ F`; modulo a prime-power divisor `m > 2` of `n` the reciprocal-root
argument then forces `n` odd. -/
private lemma not_even_top {n r : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hr : 1 < r)
    (hc : n.Coprime r)
    (h : ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    ¬ Even n := by
  intro hev
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
  have hcp : n.Coprime p := Nat.Coprime.coprime_dvd_right hpr hc
  obtain ⟨m, _, hmn, hg⟩ := prime_power_divisor hn hnp hev
  have hstep : (X ^ p - 1 : Polynomial (ZMod n)) ∣ X ^ r - 1 := by
    obtain ⟨c, hc'⟩ := hpr
    rw [hc', pow_mul]
    simpa using sub_dvd_pow_sub_pow (X ^ p : Polynomial (ZMod n)) 1 c
  have hdiv : (X ^ p - 1 : Polynomial (ZMod m)) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    have h1 := hstep.trans h
    simpa using Polynomial.map_dvd (ZMod.castHom hmn (ZMod m)) h1
  exact (Nat.not_even_iff_odd.mpr (reciprocal_odd hg hp hcp hdiv)) hev

def H1 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r → n.Coprime r →
    ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1) →
    Odd n → ¬ n.Prime → IsPrimePow n → n ^ 2 ≡ 1 [MOD r]

def H2 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r → n.Coprime r →
    ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1) →
    Odd n → ¬ n.Prime → ¬ IsPrimePow n → n ^ 2 ≡ 1 [MOD r]

theorem main : H1 → H2 → type_of% @OMA.S_wp_agrawal_s_conjecture.main := by
  intro h1 h2 n r hn hr hc hdiv
  by_cases hr1 : r = 1
  · right
    subst hr1
    exact Nat.modEq_one
  · have hr2 : 1 < r := by omega
    by_cases hone : n = 1
    · right
      subst hone
      show (1 : ℕ) ^ 2 ≡ 1 [MOD r]
      rfl
    · by_cases hprime : n.Prime
      · exact Or.inl hprime
      · by_cases hev : Even n
        · exact absurd hev (not_even_top (by omega) hprime hr2 hc hdiv)
        · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
          by_cases hip : IsPrimePow n
          · exact Or.inr (h1 n r hn hr hc hdiv hodd hprime hip)
          · exact Or.inr (h2 n r hn hr hc hdiv hodd hprime hip)

end OMA.R_wp_agrawal_s_conjecture_R2
