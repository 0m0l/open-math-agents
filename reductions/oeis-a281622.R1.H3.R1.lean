import OMAReductions.R_oeis_a281622_R1

/-!
# Reduction oeis-a281622.R1.H3.R1: both arguments are prime powers of a special shape

The step `H3` says: if `σ(u) = σ(v) = p` is prime, with `u` odd and `u ≠ v`, then `p = 31`.

* If `σ(n)` is prime then `n = q^a` is a prime power with `a ≥ 1`, since `σ` is multiplicative.
* Write `S(n) = 1 + q + ... + q^(n-1)`, so `σ(q^a) = S(a + 1)`. If `a + 1 = c * d` with `c, d ≥ 2`,
  then `S(c * d) = S(c) * (1 + q^c + ... + q^(c(d-1)))` is composite. So `a + 1` is prime.
* If `a + 1 = ℓ` is prime and `q ≡ 1 (mod ℓ)`, then `ℓ ∣ S(ℓ)` and `S(ℓ) > ℓ`, so it is composite.
* `σ(q) = q + 1` is prime only for `q = 2`.
* For a fixed prime `q`, `a ↦ σ(q^a)` is strictly increasing, so `u ≠ v` forces different primes.

So `u = q^a` with `q` an odd prime, `a ≥ 2`, `a + 1` prime and `q % (a + 1) ≠ 1`. Also
`v = r^b` with `r ≠ q`. Either `r = 2`, with `b ≥ 1` and `b + 1` prime (H1, the Mersenne case),
or `r` is odd with the same constraints as `q` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a281622_R1_H3_R1

open ArithmeticFunction

/-- The case `v = 2^b`: `σ(q^a)` is a Mersenne prime. -/
def H1 : Prop :=
  ∀ q a b : ℕ, q.Prime → q ≠ 2 → 2 ≤ a → (a + 1).Prime → q % (a + 1) ≠ 1 → 1 ≤ b →
    (b + 1).Prime → (sigma 1 (q ^ a)).Prime → sigma 1 (q ^ a) = sigma 1 (2 ^ b) →
    sigma 1 (q ^ a) = 31

/-- The case of two distinct odd primes `q ≠ r`. -/
def H2 : Prop :=
  ∀ q a r b : ℕ, q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r → 2 ≤ a → 2 ≤ b →
    (a + 1).Prime → (b + 1).Prime → q % (a + 1) ≠ 1 → r % (b + 1) ≠ 1 →
    (sigma 1 (q ^ a)).Prime → sigma 1 (q ^ a) = sigma 1 (r ^ b) → sigma 1 (q ^ a) = 31

lemma sigma_eq_one' {m : ℕ} (h : sigma 1 m = 1) : m = 1 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rw [sigma_one_apply] at h
      simp at h
    · rfl
  · exfalso
    have h1 : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hm
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
    omega

lemma ppow_of_sigma_prime {n : ℕ} (hs : (sigma 1 n).Prime) :
    ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_zero hs
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_one hs
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn n.minFac hp.one_lt.ne'
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, pow_zero, one_mul] at hnm
      exact hm (hnm ▸ Nat.minFac_dvd n)
    · exact h
  have hcop : Nat.Coprime (n.minFac ^ e) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  rcases Nat.prime_mul_iff.1 hs with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨n.minFac, e, hp, he, by rw [sigma_eq_one' h, mul_one] at hnm; exact hnm⟩
  · exfalso
    have h1 := sigma_eq_one' h
    have : n.minFac ^ e ≥ n.minFac ^ 1 := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le
    rw [pow_one] at *
    omega


lemma geom_mul (q a b : ℕ) : ∑ i ∈ Finset.range (a * b), q ^ i =
    (∑ i ∈ Finset.range a, q ^ i) * ∑ j ∈ Finset.range b, (q ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [pow_add, ← pow_mul]
    ring

lemma two_le_geom (q n : ℕ) (hq : 1 ≤ q) (hn : 2 ≤ n) : 2 ≤ ∑ i ∈ Finset.range n, q ^ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have : 1 ≤ q ^ (m + 1) := Nat.one_le_pow _ _ hq
  have : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq
  have : q ^ m ≤ ∑ i ∈ Finset.range m, q ^ i + q ^ m := Nat.le_add_left _ _
  omega

lemma composite_case (q e : ℕ) (hq : 2 ≤ q) (he : 2 ≤ e) (hp : ¬ (e + 1).Prime) :
    ¬ (∑ i ∈ Finset.range (e + 1), q ^ i).Prime := by
  have h2 : 2 ≤ e + 1 := by omega
  set a := (e + 1).minFac with ha
  have ha2 : 2 ≤ a := (Nat.minFac_prime (by omega)).two_le
  have halt : a < e + 1 := (Nat.not_prime_iff_minFac_lt h2).1 hp
  obtain ⟨b, hb⟩ := Nat.minFac_dvd (e + 1)
  rw [← ha] at hb
  have hb2 : 2 ≤ b := by
    by_contra hc
    interval_cases b <;> omega
  rw [hb, geom_mul]
  apply Nat.not_prime_mul
  · have := two_le_geom q a (by omega) ha2
    omega
  · have := two_le_geom (q ^ a) b (Nat.one_le_pow _ _ (by omega)) hb2
    omega

lemma one_mod_case (q p : ℕ) (hp : p.Prime) (hqp : q % p = 1) (hq : 2 ≤ q) :
    ¬ (∑ i ∈ Finset.range p, q ^ i).Prime := by
  have hdvd : p ∣ ∑ i ∈ Finset.range p, q ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hq1 : (q : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hqp, Nat.cast_one]
    push_cast
    simp [hq1]
  have hqgt : p < q := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.mp hc) with h | h
    · rw [Nat.mod_eq_of_lt h] at hqp
      omega
    · subst h
      simp at hqp
  intro hS
  have hp2 := hp.two_le
  rcases hS.eq_one_or_self_of_dvd p hdvd with h | h
  · omega
  · have : 1 + q ≤ ∑ i ∈ Finset.range p, q ^ i := by
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have : q ≤ q ^ (m + 1) := by
        calc q = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
      have : q ^ m ≤ ∑ i ∈ Finset.range m, q ^ i + q ^ m := Nat.le_add_left _ _
      omega
    omega

lemma geom_strict (q a b : ℕ) (hq : 1 ≤ q) (h : a < b) :
    ∑ i ∈ Finset.range a, q ^ i < ∑ i ∈ Finset.range b, q ^ i := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have : 1 ≤ q ^ (a + c) := Nat.one_le_pow _ _ hq
  omega

/-- Shape of a prime power `q^a` with `σ(q^a)` prime. -/
lemma shape (q a : ℕ) (hq : q.Prime) (ha : 1 ≤ a) (hs : (sigma 1 (q ^ a)).Prime) :
    (q = 2 ∨ 2 ≤ a) ∧ (a + 1).Prime ∧ (2 ≤ a → q % (a + 1) ≠ 1) := by
  have hq2 := hq.two_le
  have hsig : sigma 1 (q ^ a) = ∑ i ∈ Finset.range (a + 1), q ^ i :=
    sigma_one_apply_prime_pow hq
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    have hq2' : q ≠ 2 := fun h => hc (Or.inl h)
    have ha1 : a = 1 := by
      by_contra h
      exact hc (Or.inr (by omega))
    subst ha1
    rw [hsig] at hs
    simp [Finset.sum_range_succ] at hs
    rcases hq.eq_two_or_odd with h | h
    · exact hq2' h
    · have : 2 ∣ 1 + q := by omega
      rcases hs.eq_one_or_self_of_dvd 2 this with h' | h'
      · omega
      · omega
  · by_contra hc
    rcases Nat.lt_or_ge a 2 with h | h
    · have : a = 1 := by omega
      subst this
      exact hc Nat.prime_two
    · rw [hsig] at hs
      exact composite_case q a hq2 h hc hs
  · intro h hm
    rw [hsig] at hs
    have hp : (a + 1).Prime := by
      by_contra hc
      exact composite_case q a hq2 h hc hs
    exact one_mod_case q (a + 1) hp hm hq2 hs

theorem main : H1 → H2 → OMA.R_oeis_a281622_R1.H3 := by
  intro h1 h2 p u v hp hu huv hsu hsv
  obtain ⟨q, a, hq, ha, rfl⟩ := ppow_of_sigma_prime (hsu ▸ hp)
  obtain ⟨r, b, hr, hb, rfl⟩ := ppow_of_sigma_prime (hsv ▸ hp)
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hu
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  obtain ⟨hqa, hap, hqm⟩ := shape q a hq ha (hsu ▸ hp)
  obtain ⟨hrb, hbp, hrm⟩ := shape r b hr hb (hsv ▸ hp)
  have ha2 : 2 ≤ a := hqa.resolve_left hq2
  have heq : sigma 1 (q ^ a) = sigma 1 (r ^ b) := hsu.trans hsv.symm
  rw [← hsu]
  by_cases hqr : q = r
  · subst hqr
    exfalso
    rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq] at heq
    rcases lt_trichotomy a b with h | h | h
    · have := geom_strict q (a + 1) (b + 1) hq.one_lt.le (by omega)
      omega
    · exact huv (by rw [h])
    · have := geom_strict q (b + 1) (a + 1) hq.one_lt.le (by omega)
      omega
  · by_cases hr2 : r = 2
    · subst hr2
      exact h1 q a b hq hq2 ha2 hap (hqm ha2) hb hbp (hsu ▸ hp) heq
    · have hb2 : 2 ≤ b := hrb.resolve_left hr2
      exact h2 q a r b hq hr hq2 hr2 hqr ha2 hb2 hap hbp (hqm ha2) (hrm hb2) (hsu ▸ hp) heq

end OMA.R_oeis_a281622_R1_H3_R1
