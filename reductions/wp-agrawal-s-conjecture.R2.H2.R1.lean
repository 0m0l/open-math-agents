import OMAReductions.R_wp_agrawal_s_conjecture_R2

/-!
# Odd composites that are not prime powers: the two local leaves

Step `wp-agrawal-s-conjecture.R2.H2` asks: an odd composite `n` that is not a prime power,
coprime to `r`, with `(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)`, has `n^2 ≡ 1 (mod r)`.

`main` derives it from two local statements, which are, word for word, the two open leaves of the
reduction tree of `AgrawalConjecture.agrawal_conjecture`:

* `H1` = step `AgrawalConjecture.agrawal_conjecture.R2.H1.R1.H2` (squarefree `n`, `r > 4`):
  the congruence modulo each prime `p ∣ n` with the cofactor exponent `n / p`;
* `H2` = step `AgrawalConjecture.agrawal_conjecture.R2.H2` (a repeated prime factor `p`):
  the test `(X - 1)^p ≡ X^p - 1 (mod p^2, X^(q^k) - 1)` at prime-power periods `q^k`.

For squarefree `n` and `r ≤ 4` the conclusion holds because `n` is coprime to `r`; that case is
proved here. So a proof of the two Formal Conjectures leaves closes this step as well.

Credit: the descent lemmas (substitution, change of modulus, cofactor and prime-power descent, the
harmless periods dividing 24) are adapted from the merged reduction
`reductions/AgrawalConjecture.agrawal_conjecture.R2.lean` (@perturbedmuffin, PR #138499); the case
`r ≤ 4` follows the merged proof `proofs/AgrawalConjecture.agrawal_conjecture.R2.H1.R1.H1.lean`
(@moopmopper, PR #221396).
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R2_H2_R1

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


private theorem small_modulus {n r : ℕ} (hr0 : 0 < r) (hcop : n.Coprime r) (hr4 : r ≤ 4) :
    (n ^ 2 : ZMod r) = 1 := by
  have hmod : ((n % r : ℕ) : ZMod r) = (n : ZMod r) := ZMod.natCast_mod n r
  rw [← hmod]
  have hlt : n % r < r := Nat.mod_lt n hr0
  obtain ⟨s, hs⟩ : ∃ s, s = n % r := ⟨_, rfl⟩
  rw [← hs] at hlt ⊢
  interval_cases r <;> interval_cases s <;>
    first
    | decide
    | (exfalso
       first
       | exact absurd (Nat.Coprime.coprime_dvd_left (by omega : 2 ∣ n) hcop) (by decide)
       | exact absurd (Nat.Coprime.coprime_dvd_left (by omega : 3 ∣ n) hcop) (by decide))

private theorem cofactor_descent {n r p : ℕ} (hp : p.Prime) (hc : n.Coprime r) (hpn : p ∣ n)
    (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _)) X) ^ n - 1) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod p)[X]) ^ r - 1} : Set _)) X) - 1) ^ (n / p) = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod p)[X]) ^ r - 1} : Set _)) X) ^ (n / p) - 1 := by
  have hlocal := change_modulus hpn dvd_rfl h
  have hprime : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod p)[X]) ^ r - 1} : Set _)) X) - 1) ^ p = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod p)[X]) ^ r - 1} : Set _)) X) ^ p - 1 :=
    prime_power_descent (k := 0) hp hc (by simp) hlocal (by simp)
  have hpr := Nat.Coprime.of_dvd_left hpn hc
  apply cancel_substitution hpr
  rw [← hprime, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' hpn, hlocal]

/-- Squarefree composites, `r > 4`: the open core, written with the local congruences. -/
def H1 : Prop := ∀ n r : ℕ, 1 < n → ¬ n.Prime → Squarefree n → 0 < r →
  n.Coprime r → 4 < r →
    (∀ p : ℕ, p.Prime → p ∣ n →
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod p))^r - 1} : Set _))
        ((Polynomial.X - 1)^(n / p)) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod p))^r - 1} : Set _))
        (Polynomial.X^(n / p) - 1)) →
    (n^2 : ZMod r) = 1

/-- A repeated prime passes the prime-square test only at periods `2^k ∣ 8` and `3`. -/
def H2 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → 0 < k → p.Coprime q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    (q = 2 ∧ k ≤ 3) ∨ (q = 3 ∧ k = 1)

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R2.H2 := by
  unfold OMA.R_wp_agrawal_s_conjecture_R2.H2
  intro h1 h2 n r hn hr hc hdiv hodd hnp hpp
  have passN := pass_of_dvd hdiv
  by_cases hone : n = 1
  · subst hone
    show (1 : ℕ) ^ 2 ≡ 1 [MOD r]
    rfl
  have hn1 : 1 < n := by omega
  by_cases hFree : Squarefree n
  · by_cases hr4 : r ≤ 4
    · have hz := small_modulus hr hc hr4
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact hz)
    · have hr4' : 4 < r := by omega
      have hz := h1 n r hn1 hnp hFree hr hc hr4' (fun p hp hpn => by
        have hd := cofactor_descent hp hc hpn passN
        simpa only [map_sub, map_pow, map_one] using hd)
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact hz)
  · rw [Nat.squarefree_iff_prime_squarefree] at hFree
    push Not at hFree
    obtain ⟨p, hp, hp2⟩ := hFree
    have hp2' : p ^ 2 ∣ n := by simpa [pow_two] using hp2
    refine repeated_branch hn hp hp2' hc passN ?_
    intro q k hq hk hpq hpass
    exact h2 p q k hp hq hk hpq (by simpa only [map_sub, map_pow, map_one] using hpass)

end OMA.R_wp_agrawal_s_conjecture_R2_H2_R1
