import OMAReductions.R_wp_agrawal_s_conjecture_R2

/-!
# Odd prime powers: descent to the prime-square test

Step `wp-agrawal-s-conjecture.R2.H1` asks: an odd composite prime power `n = p^a` (`a ≥ 2`)
coprime to `r` that satisfies `(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)` has `n^2 ≡ 1 (mod r)`.

`main` derives it from the local test modulo `p^2` at each prime-power period `q^k` exactly
dividing `r`: `(X - 1)^p ≡ X^p - 1 (mod p^2, X^(q^k) - 1)`. That test is split by the size of `q`:

* `H1` (`q ≥ 5`): the test never holds.
* `H2` (`q ∈ {2, 3}`): it holds only for `2^k` with `k ≤ 3` and for `3^1`.

Together `H1` and `H2` are exactly step `AgrawalConjecture.agrawal_conjecture.R2.H2` of the
Formal Conjectures statement, so a proof of that step proves both.
Neither is proved in general, and a computer search over the primes `p ≤ 10^6` found no exception.
For a period `q^k` the test asks `ζ - 1` to be congruent modulo `p^2` to a root of unity in each
cyclotomic factor, a condition of Wieferich type: it forces `q^(p-1) ≡ 1 (mod p^2)`, and for `q^k = 5`
it forces `p` to be a Wall–Sun–Sun prime and a base-5 Wieferich prime at once.

Credit: the descent lemmas (substitution, change of modulus, prime-power descent, the harmless
periods dividing 24) are adapted from the merged reduction
`reductions/AgrawalConjecture.agrawal_conjecture.R2.lean` (@perturbedmuffin, PR #138499).
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R2_H1_R1

private theorem generator_pow (c r : ℕ) : (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ r = 1 := by
  apply sub_eq_zero.mp
  simpa only [map_sub, map_pow, map_one] using
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)) :
      Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))
        ((X : (ZMod c)[X]) ^ r - 1) = 0)

private theorem exists_eval {c r : ℕ} {S : Type*} [CommRing S] (f : ZMod c →+* S) (y : S)
    (hy : y ^ r = 1) : ∃ g : ((ZMod c)[X] ⧸ Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) →+* S, g (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) = y := by
  refine ⟨Ideal.Quotient.lift _ (Polynomial.eval₂RingHom f y) ?_, ?_⟩
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    simp [hy]
  · simp

private theorem exists_subst (c r t : ℕ) :
    ∃ g : ((ZMod c)[X] ⧸ Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) →+* ((ZMod c)[X] ⧸ Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)), g (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t :=
  exists_eval ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))).comp C)
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t) (by rw [← pow_mul, mul_comm t r, pow_mul, generator_pow, one_pow])

private theorem substitute {c r t n : ℕ}
    (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ n - 1) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t - 1) ^ n = ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t) ^ n - 1 := by
  obtain ⟨g, hg⟩ := exists_subst c r t
  simpa only [map_sub, map_pow, map_one, hg] using congrArg g h

private theorem cancel_substitution {c r t n : ℕ} (hc : t.Coprime r)
    (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t - 1) ^ n = ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t) ^ n - 1) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ n - 1 := by
  let b := (t⁻¹ : ZMod r).val
  have ht : b * t ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa [b] using ZMod.val_inv_mul hc)
  have hb : (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ (b * t) = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) := by
    simpa only [pow_one] using pow_eq_pow_of_modEq ht (generator_pow c r)
  have e : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ b) ^ t = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) := by rw [← pow_mul, hb]
  obtain ⟨g, hg⟩ := exists_subst c r b
  have := congrArg g h
  simp only [map_sub, map_pow, map_one, hg] at this
  rw [e] at this
  exact this

private theorem change_modulus {c r c' r' n : ℕ} (hc : c' ∣ c) (hr : r' ∣ r)
    (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ n - 1) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _)) X) ^ n - 1 := by
  have hy : (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _)) X) ^ r = 1 := by
    obtain ⟨k, rfl⟩ := hr
    rw [pow_mul, generator_pow, one_pow]
  obtain ⟨g, hg⟩ := exists_eval
    (((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _))).comp C).comp
      (ZMod.castHom hc (ZMod c'))) (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _)) X) hy
  simpa only [map_sub, map_pow, map_one, hg] using congrArg g h

private theorem prime_agreement {R : Type*} [CommRing R] (x : R) {p : ℕ} (hp : p.Prime) :
    (p : R) ∣ (x - 1) ^ p - (x ^ p - 1) := by
  obtain ⟨z, hz⟩ := exists_add_pow_prime_eq hp (x - 1) (1 : R)
  rw [sub_add_cancel, one_pow, mul_one] at hz
  exact ⟨-(x - 1) * z, by linear_combination -hz⟩

private theorem prime_power_descent {c r p k n : ℕ} (hp : p.Prime) (hc : n.Coprime r)
    (hn : p ^ k ∣ n) (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ n - 1) (hck : c ∣ p ^ (k + 1)) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ p = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ p - 1 := by
  have hzero : ((p : ℕ) : ((ZMod c)[X] ⧸ Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))) ^ (k + 1) = 0 := by
    have hcast : ((p ^ (k + 1) : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hck
    have := congrArg ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))).comp C)
      hcast
    rw [map_natCast, map_zero] at this
    simpa only [Nat.cast_pow] using this
  have hpow : (((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ p) ^ n = ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ p - 1) ^ n := by
    obtain ⟨m, hm⟩ := hn
    have hagree := dvd_sub_pow_of_dvd_sub (prime_agreement (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) hp) k
    rw [hzero, zero_dvd_iff, sub_eq_zero] at hagree
    rw [hm, pow_mul, pow_mul, hagree]
  have hs := substitute (t := p) h
  apply cancel_substitution hc (t := n)
  rw [← h, ← pow_mul, mul_comm n p, pow_mul, hpow, hs, ← pow_mul, mul_comm p n, pow_mul]

private theorem harmless_prime_power {n q k : ℕ} (hc : n.Coprime (q ^ k))
    (hk : 0 < k) (h : (q = 2 ∧ k ≤ 3) ∨ (q = 3 ∧ k = 1)) :
    q ^ k ∣ n ^ 2 - 1 := by
  rcases h with ⟨rfl, hk3⟩ | ⟨rfl, rfl⟩
  · have hd : (2 : ℕ) ∣ 2 ^ k := dvd_pow_self _ hk.ne'
    have hc2 := Nat.Coprime.of_dvd_right hd hc
    have hn : n % 2 = 1 := by
      by_contra hn
      have htwo : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.dvd_gcd htwo (dvd_refl 2)
      rw [hc2] at this
      norm_num at this
    have hm : n ^ 2 ≡ 1 [MOD 8] := by
      have ha : n ≡ n % 8 [MOD 8] := (Nat.mod_modEq _ _).symm
      have hb : (n % 8) ^ 2 ≡ 1 [MOD 8] := by
        have hlt := Nat.mod_lt n (by decide : 0 < 8)
        have hodd : n % 8 % 2 = 1 := by omega
        interval_cases (n % 8) <;> first | decide | omega
      exact (ha.pow 2).trans hb
    exact (show 2 ^ k ∣ 8 from pow_dvd_pow 2 hk3).trans hm.symm.dvd'
  · simp only [pow_one] at hc ⊢
    have hn : n % 3 ≠ 0 := by
      intro hn
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hn) (dvd_refl 3)
      rw [hc] at this
      norm_num at this
    have ha : n ≡ n % 3 [MOD 3] := (Nat.mod_modEq _ _).symm
    have hb : (n % 3) ^ 2 ≡ 1 [MOD 3] := by
      have hlt := Nat.mod_lt n (by decide : 0 < 3)
      interval_cases (n % 3) <;> first | decide | omega
    exact ((ha.pow 2).trans hb).symm.dvd'

private theorem pass_of_dvd {n r : ℕ}
    (h : ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _)) X) ^ n - 1 := by
  have h' : (X - 1) ^ n - (X ^ n - 1) ∈
      Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _) := Ideal.mem_span_singleton.mpr h
  simpa only [map_sub, map_pow, map_one] using Ideal.Quotient.eq.mpr h'

/-- The non-squarefree branch: a repeated prime `p` forces `n ^ 2 ≡ 1 (mod r)` once the
prime-square test only passes at the harmless periods. -/
private theorem repeated_branch {n r p : ℕ} (hn : 0 < n) (hp : p.Prime) (hp2' : p ^ 2 ∣ n)
    (hc : n.Coprime r) (passN : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _)) X) ^ n - 1)
    (hRep : ∀ q k : ℕ, q.Prime → 0 < k → p.Coprime q →
      ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod (p ^ 2))[X]) ^ (q ^ k) - 1} : Set _)) X) - 1) ^ p = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod (p ^ 2))[X]) ^ (q ^ k) - 1} : Set _)) X) ^ p - 1 →
        (q = 2 ∧ k ≤ 3) ∨ (q = 3 ∧ k = 1)) :
    n ^ 2 ≡ 1 [MOD r] := by
  have hdiv : r ∣ n ^ 2 - 1 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro q k hq hqk
    by_cases hk : k = 0
    · simp [hk]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hqdiv : q ∣ r := (dvd_pow_self _ hk).trans hqk
    have hpd : p ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp2'
    have hpq := Nat.Coprime.of_dvd_right hqdiv (Nat.Coprime.of_dvd_left hpd hc)
    have hlocal := change_modulus hp2' hqk passN
    have hpPass := prime_power_descent (k := 2) hp (Nat.Coprime.of_dvd_right hqk hc) hp2' hlocal
        (pow_dvd_pow p (by decide))
    exact harmless_prime_power (Nat.Coprime.of_dvd_right hqk hc) hkpos
      (hRep q k hq hkpos hpq hpPass)
  exact ((Nat.modEq_iff_dvd' (Nat.pos_of_ne_zero (pow_ne_zero 2 hn.ne'))).2 hdiv).symm


/-- The prime-square test at a prime-power period `q^k` with `q ≥ 5` never holds. -/
def H1 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → 0 < k → p.Coprime q → 5 ≤ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

/-- At periods `2^k` and `3^k` the prime-square test holds only when `2^k ∣ 8` or `3^k = 3`. -/
def H2 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → 0 < k → p.Coprime q → q ≤ 3 →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    (q = 2 ∧ k ≤ 3) ∨ (q = 3 ∧ k = 1)

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R2.H1 := by
  unfold OMA.R_wp_agrawal_s_conjecture_R2.H1
  intro h1 h2 n r hn hr hc hdiv hodd hnp hpp
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have h1a : a = 1 := by omega
    subst h1a
    exact hnp (by simpa using hp)
  refine repeated_branch hn hp (pow_dvd_pow p ha2) hc (pass_of_dvd hdiv) ?_
  intro q k hq hk hpq hpass
  have hpass' : Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) := by
    simpa only [map_sub, map_pow, map_one] using hpass
  by_cases hle : q ≤ 3
  · exact h2 p q k hp hq hk hpq hle hpass'
  · have h5 : 5 ≤ q := by
      by_contra hlt
      have h4 : q = 4 := by have := hq.two_le; omega
      subst h4
      exact absurd hq (by decide)
    exact (h1 p q k hp hq hk hpq h5 hpass').elim

end OMA.R_wp_agrawal_s_conjecture_R2_H1_R1
