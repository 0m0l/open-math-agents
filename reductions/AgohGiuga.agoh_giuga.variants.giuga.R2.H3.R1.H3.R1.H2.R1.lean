import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1

-- Reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2.R1 of step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2
-- Credit: @subham-n

/-!
# Reduction of Agoh-Giuga step R2.H3.R1.H3.R1.H2 (3 ∤ n, p ≡ 3 mod 4, ω ≡ 5 mod 8, k ≡ 4 mod 8)

Splits `AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2` into 4 strengthened subcases along
`(k = 4 vs 12 ≤ k) × ((∃ r ∈ n.primeFactors, r % 12 = 7) vs (∀ p ∈ n.primeFactors, p % 12 = 11))`:

1. **Universal cofactor & Borwein structural package** for the two largest prime factors `p < q` of `n`,
   `m = n / (p * q)`, `D = ∑ r ∈ m.primeFactors, m / r`, `A = m - D % m`,
   `L = m.primeFactors.lcm (fun r => (r - 1) / 2)`:
   - Balance `A * (p * q) + 1 = m * (p + q)`, `D + A = k * m`, hyperbola
     `(A * p - m) * (A * q - m) = m ^ 2 - A`, coprimality `Nat.Coprime A m` and `Nat.Coprime m (2 * L)`.
   - Exact modular laws: `m % 4 = 3`, `A % 8 = 1`, `A % 3 ≠ 2`, `4 ∣ A * p - m`, `4 ∣ A * q - m`,
     `16 ∣ m ^ 2 - A`, and `(m % 8 = 7 ∧ A % 16 = 1) ∨ (m % 8 = 3 ∧ A % 16 = 9)`.
   - Sharp Borwein bounds from `d = gcd(p - 1, q - 1) ∣ A - 1` with `d % 4 = 2` and `8 ∣ A - 1`
     (hence `4 * d ≤ A - 1`): `2 * q < m`, `8 * p < 3 * A ^ 2`, `8 * m < 3 * A ^ 3`, `32 * n < A ^ 8`,
     and `3 * A * ((q - p) / 2) ^ 2 < m ^ 2`.
   - Korselt/discriminant divisibility: `2 * L ∣ n - 1`, `¬ (2 ∣ L)`, and
     `(L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))`.
   - Unconditional harmonic divisor-sum bound `3 * (k - 1/p - 1/q) < ∑_{d ∣ L} 1/d` via the `χ_3`
     positivity inequality (using `((r - 1) / 2) % 3 ≠ 1` for all `r % 12 ∈ {7, 11}`).
2. **Branch-specific congruences, Selberg-sieve `ω(n)` upgrades, and Euler-product `ω(L)` lower bounds**:
   - `H1` (`k = 4`, `∃ r ∈ P, r % 12 = 7`): `n % 12 = 7`, `10 ^ 46 ≤ ω(n)`, `5000 ≤ ω(L)`.
   - `H2` (`k = 4`, `∀ p ∈ P, p % 12 = 11`): `n % 12 = 11`, `ω(n) % 24 = 21`, `¬ (3 ∣ L)`,
     `m % 12 = 11`, `A % 24 = 1`, `(m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)`,
     `4 * (4 - 1/p - 1/q) < ∑_{d ∣ L} 1/d`, `10 ^ 1800 ≤ ω(n)`, `350000 ≤ ω(L)`.
   - `H3` (`12 ≤ k`, `∃ r ∈ P, r % 12 = 7`): `n % 12 = 7`, `10 ^ 55000 ≤ ω(n)`, `7500000 ≤ ω(L)`.
   - `H4` (`12 ≤ k`, `∀ p ∈ P, p % 12 = 11`): `n % 12 = 11`, `ω(n) % 3 = (2 * k + 1) % 3`, `¬ (3 ∣ L)`,
     `m % 12 = 11`, `A % 24 = 1`, `(m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)`,
     `4 * (k - 1/p - 1/q) < ∑_{d ∣ L} 1/d`, `10 ^ 2600000000 ≤ ω(n)`, `2000000000 ≤ ω(L)`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1

open scoped BigOperators
open OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1 (sum_div_eq_mul_add_one prod_primeFactors_of_sqf)

/- ## Section 1: Cofactor balance, modular laws, Borwein bounds, and discriminant divisibility -/


private lemma prod_pf_of_sqf {n : ℕ} (hn : Squarefree n) (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hle : n.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hn0).mp hn p
  have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
    (Nat.prime_of_mem_primeFactors hp) hn0 (Nat.dvd_of_mem_primeFactors hp)
  have heq : n.factorization p = 1 := by omega
  simp [heq]



private lemma cofactor_pf_eq {n p q : ℕ} (hsqf : Squarefree n)
    (hp_mem : p ∈ n.primeFactors) (hq_mem : q ∈ n.primeFactors) (hpq : p < q) :
    (n / (p * q)).primeFactors = (n.primeFactors.erase q).erase p ∧
      n / (p * q) * (p * q) = n := by
  have hn0 : n ≠ 0 := hsqf.ne_zero
  have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hpq.ne
  have hpq_dvd : p * q ∣ n :=
    hpq_cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
      (Nat.dvd_of_mem_primeFactors hq_mem)
  let m := n / (p * q)
  have hm_eq : m * (p * q) = n := Nat.div_mul_cancel hpq_dvd
  have hm0 : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpq_dvd)
    (Nat.mul_pos hp_pr.pos hq_pr.pos)).ne'
  have hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p := by
    have h1 : n.primeFactors = (m * p).primeFactors ∪ q.primeFactors := by
      rw [← hm_eq, ← mul_assoc, Nat.primeFactors_mul (mul_ne_zero hm0 hp_pr.ne_zero) hq_pr.ne_zero]
    have hmp_cop : Nat.Coprime (m * p) q := by
      have hsq_pq : Squarefree ((m * p) * q) := by rwa [mul_assoc, hm_eq]
      exact (Nat.squarefree_mul_iff.mp hsq_pq).1
    have hq_not_mp : q ∉ (m * p).primeFactors := fun hq_in =>
      (hq_pr.coprime_iff_not_dvd.mp hmp_cop.symm) (Nat.dvd_of_mem_primeFactors hq_in)
    have h2 : n.primeFactors.erase q = (m * p).primeFactors := by
      rw [h1, hq_pr.primeFactors, Finset.union_comm, Finset.singleton_union,
        Finset.erase_insert hq_not_mp]
    have hmp_sqf : Squarefree (m * p) :=
      hsqf.squarefree_of_dvd ⟨q, by rw [← hm_eq, mul_assoc]⟩
    have hm_p_cop : Nat.Coprime m p := (Nat.squarefree_mul_iff.mp hmp_sqf).1
    have hp_not_m : p ∉ m.primeFactors := fun hp_in =>
      (hp_pr.coprime_iff_not_dvd.mp hm_p_cop.symm) (Nat.dvd_of_mem_primeFactors hp_in)
    rw [h2, Nat.primeFactors_mul hm0 hp_pr.ne_zero, hp_pr.primeFactors, Finset.union_comm,
      Finset.singleton_union, Finset.erase_insert hp_not_m]
  exact ⟨hm_pf_eq, hm_eq⟩




private lemma twice_halfKorseltLcm_dvd_ne {s : Finset ℕ} {n : ℕ} (hne : s.Nonempty)
    (hodd : ∀ r ∈ s, Odd r) (hk : ∀ r ∈ s, r - 1 ∣ n - 1) :
    2 * (s.lcm fun r => (r - 1) / 2) ∣ n - 1 := by
  obtain ⟨r0, hr0⟩ := hne
  obtain ⟨u0, hu0⟩ := hk r0 hr0
  obtain ⟨_, _⟩ := hodd r0 hr0
  have hr0_even : r0 - 1 = 2 * ((r0 - 1) / 2) := by omega
  have hw : n - 1 = 2 * (((r0 - 1) / 2) * u0) := by
    calc n - 1 = (r0 - 1) * u0 := hu0
      _ = (2 * ((r0 - 1) / 2)) * u0 := by conv_lhs => rw [hr0_even]
      _ = 2 * (((r0 - 1) / 2) * u0) := by ring
  rw [hw]
  apply Nat.mul_dvd_mul_left
  refine Finset.lcm_dvd ?_
  intro r hr
  obtain ⟨x, hx⟩ := hk r hr
  obtain ⟨_, _⟩ := hodd r hr
  have hh : r - 1 = 2 * ((r - 1) / 2) := by omega
  rw [hh, mul_assoc] at hx
  exact ⟨x, Nat.eq_of_mul_eq_mul_left (by decide) (hw.symm.trans hx)⟩

private lemma cofactor_discriminant_square {m a p q L : ℤ}
    (h : a * (p * q) + 1 = m * (p + q)) (hK : L ∣ m * (p * q) - 1) :
    L ∣ (m ^ 2 * (q - p)) ^ 2 - ((a + m) ^ 2 - 4 * m ^ 3) := by
  obtain ⟨u, hu⟩ := hK
  have hsum : m ^ 2 * (p + q) = a + m + a * (L * u) := by
    linear_combination -m * h + a * hu
  have hv : m ^ 4 * (p * q) = m ^ 3 * (1 + L * u) := by
    linear_combination m ^ 3 * hu
  refine ⟨u * (a ^ 2 * (L * u) + 2 * a * (a + m) - 4 * m ^ 3), ?_⟩
  calc
    _ = (m ^ 2 * (p + q)) ^ 2 - 4 * (m ^ 4 * (p * q)) -
        ((a + m) ^ 2 - 4 * m ^ 3) := by ring
    _ = _ := by rw [hsum, hv]; ring

private lemma not_prime_dvd_finset_lcm {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ r ∈ s, ¬ (q ∣ f r)) : ¬ (q ∣ s.lcm f) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hq.not_dvd_one
  | @insert a s has ih =>
    rw [Finset.lcm_insert]
    intro hdvd
    have hmul : q ∣ f a * s.lcm f := hdvd.trans (Nat.lcm_dvd_mul (f a) (s.lcm f))
    rcases hq.dvd_mul.mp hmul with ha | hs
    · exact hf a (Finset.mem_insert_self a s) ha
    · exact ih (fun r hr => hf r (Finset.mem_insert_of_mem hr)) hs

private lemma prod_mod4_of_all_mod4_eq3 (s : Finset ℕ) (hs : ∀ r ∈ s, r % 4 = 3) :
    (∏ r ∈ s, r) % 4 = if s.card % 2 = 0 then 1 else 3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_mod]
    have ha4 : a % 4 = 3 := hs a (Finset.mem_insert_self a s)
    have ih' := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    rw [ha4, ih']
    by_cases h : s.card % 2 = 0
    · have h2 : (s.card + 1) % 2 ≠ 0 := by omega
      simp [h, h2]
    · have h2 : (s.card + 1) % 2 = 0 := by omega
      simp [h, h2]

private lemma prod_mod3_of_all_mod3_eq2 (s : Finset ℕ) (hs : ∀ r ∈ s, r % 3 = 2) :
    (∏ r ∈ s, r) % 3 = if s.card % 2 = 0 then 1 else 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_mod]
    have ha3 : a % 3 = 2 := hs a (Finset.mem_insert_self a s)
    have ih' := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    rw [ha3, ih']
    by_cases h : s.card % 2 = 0
    · have h2 : (s.card + 1) % 2 ≠ 0 := by omega
      simp [h, h2]
    · have h2 : (s.card + 1) % 2 = 0 := by omega
      simp [h, h2]

private lemma sum_mod3_of_all_mod3_eq2 (s : Finset ℕ) (hs : ∀ r ∈ s, r % 3 = 2) :
    (∑ r ∈ s, r) % 3 = (2 * s.card) % 3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mod]
    have ha3 : a % 3 = 2 := hs a (Finset.mem_insert_self a s)
    have ih' := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    omega

private lemma cofactor_balance_and_mods {k p q m D A : ℕ}
    (hm_pos : 0 < m) (hm3 : ¬ (3 ∣ m)) (hm4 : m % 4 = 3)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hp3 : ¬ (3 ∣ p)) (hq3 : ¬ (3 ∣ q))
    (hpq : p < q) (hp_ge7 : 7 ≤ p)
    (hA_def : A = m - D % m)
    (hsum_rel : k * m * (p * q) + 1 = m * (p + q) + p * q * D) :
    A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      A * p < 2 * m ∧ A < m ∧ A % 8 = 1 ∧ A % 3 ≠ 2 ∧
      4 ∣ A * p - m ∧ 4 ∣ A * q - m ∧ 16 ∣ m ^ 2 - A ∧
      ((m % 8 = 7 ∧ A % 16 = 1) ∨ (m % 8 = 3 ∧ A % 16 = 9)) := by
  have hD_lt_km : D < k * m := by
    have h1 : 1 ≤ m * (p + q) := by nlinarith
    by_contra hle
    have hkml : k * m ≤ D := by omega
    have hmul : k * m * (p * q) ≤ D * (p * q) := Nat.mul_le_mul_right _ hkml
    nlinarith
  let A' := k * m - D
  have hA'_pos : 0 < A' := by omega
  have hA'_bal : A' * (p * q) + 1 = m * (p + q) := by
    have hkD : A' + D = k * m := Nat.sub_add_cancel hD_lt_km.le
    have hmul : (A' + D) * (p * q) = k * m * (p * q) := congrArg (· * (p * q)) hkD
    have hadd : (A' + D) * (p * q) = A' * (p * q) + p * q * D := by ring
    linarith
  have hA'_p : A' * p < 2 * m := by
    have hlt1 : A' * (p * q) < m * (p + q) := by omega
    have hlt2 : m * (p + q) < 2 * m * q := by nlinarith only [hm_pos, hpq]
    have hlt3 : A' * p * q < 2 * m * q := by linarith
    exact Nat.lt_of_mul_lt_mul_right hlt3
  have hA'_lt_m : A' < m := by
    have h2p : A' * 2 ≤ A' * p := Nat.mul_le_mul_left A' (by omega)
    omega
  have hA'_eq : A' = A := by
    have hD_mod_ne0 : D % m ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h0
      have hkc_le : c ≤ k := by nlinarith only [hD_lt_km, hc, hm_pos]
      have hsub : A' = m * (k - c) := by
        dsimp only [A']
        rw [hc, mul_comm k m, ← Nat.mul_sub]
      have hkc_pos : 1 ≤ k - c := by
        by_contra h0'; have : k - c = 0 := by omega
        rw [this, mul_zero] at hsub; omega
      have hle_m : m ≤ A' := by rw [hsub]; exact Nat.le_mul_of_pos_right m hkc_pos
      omega
    have hdiv_D : D = m * (D / m) + D % m := (Nat.div_add_mod D m).symm
    have hDm_lt : D / m < k := by
      have hdm_le : m * (D / m) ≤ D := by rw [mul_comm]; exact Nat.div_mul_le_self D m
      by_contra hge
      have hk_le : k ≤ D / m := by omega
      have hkm_le : k * m ≤ m * (D / m) := by nlinarith only [hk_le]
      omega
    have h1 : D % m < m := Nat.mod_lt D hm_pos
    have hA_sub : A' = m * (k - D / m - 1) + (m - D % m) := by
      have hk_eq : k = (k - D / m - 1) + (D / m) + 1 := by omega
      have hkm_eq : k * m = m * (k - D / m - 1) + m * (D / m) + m := by
        calc k * m = ((k - D / m - 1) + (D / m) + 1) * m := by rw [← hk_eq]
          _ = m * (k - D / m - 1) + m * (D / m) + m := by ring
      have hadd : A' + (m * (D / m) + D % m) = m * (k - D / m - 1) + m * (D / m) + m := by
        rw [← hdiv_D]; dsimp only [A']; rw [Nat.sub_add_cancel hD_lt_km.le, hkm_eq]
      omega
    have hkc0 : k - D / m - 1 = 0 := by
      by_contra hne
      have : 1 ≤ k - D / m - 1 := by omega
      have hmul : m ≤ m * (k - D / m - 1) := Nat.le_mul_of_pos_right m this
      omega
    rw [hkc0, mul_zero, zero_add] at hA_sub
    exact hA_sub.trans hA_def.symm
  have hbal : A * (p * q) + 1 = m * (p + q) := hA'_eq ▸ hA'_bal
  have hDA : D + A = k * m := by
    have : A' + D = k * m := Nat.sub_add_cancel hD_lt_km.le
    omega
  have hAp_lt_2m : A * p < 2 * m := hA'_eq ▸ hA'_p
  have hA_lt_m : A < m := hA'_eq ▸ hA'_lt_m
  have hA4 : A % 4 = 1 := by
    have h := congrArg (· % 4) hbal
    rw [Nat.add_mod, Nat.mul_mod A (p * q), Nat.mul_mod p q,
      Nat.mul_mod m (p + q), Nat.add_mod p q, hp4, hq4, hm4] at h
    omega
  have hm_lt_Ap : m < A * p := by
    have hlt : m * q < A * (p * q) := by
      have : m * p < m * q := Nat.mul_lt_mul_of_pos_left hpq hm_pos
      have : m * (p + q) = m * p + m * q := by ring
      have : A * (p * q) + 1 = m * p + m * q := by linarith
      have hmp1 : 1 < m * p := by nlinarith only [hm_pos, hp_ge7]
      linarith
    have hlt' : m * q < (A * p) * q := by linarith [show A * (p * q) = (A * p) * q by ring]
    exact Nat.lt_of_mul_lt_mul_right hlt'
  have hm_lt_Aq : m < A * q := by
    have : A * p < A * q := Nat.mul_lt_mul_of_pos_left hpq (by omega)
    omega
  have h4p : 4 ∣ A * p - m := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (A * p) % 4 = 3 := by rw [Nat.mul_mod, hA4, hp4]
    omega
  have h4q : 4 ∣ A * q - m := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (A * q) % 4 = 3 := by rw [Nat.mul_mod, hA4, hq4]
    omega
  have hhyp : (A * p - m) * (A * q - m) = m ^ 2 - A := by
    have hZ : ((A * p - m : ℕ) : ℤ) * ((A * q - m : ℕ) : ℤ) = ((m ^ 2 - A : ℕ) : ℤ) := by
      have hA_le_m2 : A ≤ m ^ 2 := by nlinarith only [hA_lt_m, hm_pos]
      zify [hm_lt_Ap.le, hm_lt_Aq.le, hA_le_m2]
      have hbalZ : (A : ℤ) * ((p : ℤ) * q) + 1 = m * (p + q) := by exact_mod_cast hbal
      linear_combination (A : ℤ) * hbalZ
    exact_mod_cast hZ
  have h16 : 16 ∣ m ^ 2 - A := by
    rw [← hhyp]
    have hmul := mul_dvd_mul h4p h4q
    simpa using hmul
  have hmA16 : (m % 8 = 7 ∧ A % 16 = 1) ∨ (m % 8 = 3 ∧ A % 16 = 9) := by
    have h16_mod : (m ^ 2 - A) % 16 = 0 := Nat.mod_eq_zero_of_dvd h16
    have hA_le_m2 : A ≤ m ^ 2 := by nlinarith only [hA_lt_m, hm_pos]
    have hmod_eq : m ^ 2 % 16 = A % 16 := by omega
    have hm16 : m % 16 = 3 ∨ m % 16 = 7 ∨ m % 16 = 11 ∨ m % 16 = 15 := by omega
    have hsq : m ^ 2 % 16 = (m % 16) * (m % 16) % 16 := by
      rw [sq, Nat.mul_mod]
    rcases hm16 with h | h | h | h
    · rw [h] at hsq; right; omega
    · rw [h] at hsq; left; omega
    · rw [h] at hsq; right; omega
    · rw [h] at hsq; left; omega
  have hA8 : A % 8 = 1 := by rcases hmA16 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hA3 : A % 3 ≠ 2 := by
    have hm3' : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hp3' : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hq3' : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have h := congrArg (· % 3) hbal
    rw [Nat.add_mod, Nat.mul_mod A (p * q), Nat.mul_mod p q,
      Nat.mul_mod m (p + q), Nat.add_mod p q] at h
    rcases hm3' with hm3' | hm3' <;> rcases hp3' with hp3' | hp3' <;> rcases hq3' with hq3' | hq3' <;>
      simp [hm3', hp3', hq3'] at h <;> omega
  exact ⟨hbal, hDA, hAp_lt_2m, hA_lt_m, hA8, hA3, h4p, h4q, h16, hmA16⟩

private lemma cofactor_coprime_div_bounds {n m p q A L : ℕ}
    (hm_pos : 0 < m) (hm4 : m % 4 = 3) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hp_ge7 : 7 ≤ p) (hpq : p < q)
    (hm_eq : m * (p * q) = n) (hbal : A * (p * q) + 1 = m * (p + q))
    (hAp_lt_2m : A * p < 2 * m) (hA_lt_m : A < m) (hA8 : A % 8 = 1)
    (h2L_dvd : 2 * L ∣ n - 1)
    (hpdiv_p : p * (p - 1) ∣ n / p - 1) (hpdiv_q : q * (q - 1) ∣ n / q - 1) :
    Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      ∃ u t : ℕ, m * p = q * (q - 1) * u + 1 ∧ m * q = p * (p - 1) * t + 1 ∧
        A * p = m + (q - 1) * u ∧ A * q = m + (p - 1) * t ∧ 2 ≤ u ∧ 2 * u < A := by
  have hm_lt_Ap : m < A * p := by
    have hlt : m * q < A * (p * q) := by
      have : m * p < m * q := Nat.mul_lt_mul_of_pos_left hpq hm_pos
      have : m * (p + q) = m * p + m * q := by ring
      have hmp1 : 1 < m * p := by nlinarith only [hm_pos, hp_ge7]
      linarith
    have hlt' : m * q < (A * p) * q := by linarith [show A * (p * q) = (A * p) * q by ring]
    exact Nat.lt_of_mul_lt_mul_right hlt'
  have hm_lt_Aq : m < A * q := by
    have : A * p < A * q := Nat.mul_lt_mul_of_pos_left hpq (by omega)
    omega
  have hhyp : (A * p - m) * (A * q - m) = m ^ 2 - A := by
    have hZ : ((A * p - m : ℕ) : ℤ) * ((A * q - m : ℕ) : ℤ) = ((m ^ 2 - A : ℕ) : ℤ) := by
      have hA_le_m2 : A ≤ m ^ 2 := by nlinarith only [hA_lt_m, hm_pos]
      zify [hm_lt_Ap.le, hm_lt_Aq.le, hA_le_m2]
      have hbalZ : (A : ℤ) * ((p : ℤ) * q) + 1 = m * (p + q) := by exact_mod_cast hbal
      linear_combination (A : ℤ) * hbalZ
    exact_mod_cast hZ
  have hcop_Am : Nat.Coprime A m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd A m ∣ A * (p * q) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left A m) _
    have hd2 : Nat.gcd A m ∣ m * (p + q) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right A m) _
    have hd3 : Nat.gcd A m ∣ 1 := by
      have hsub : m * (p + q) - A * (p * q) = 1 := by omega
      rw [← hsub]; exact Nat.dvd_sub hd2 hd1
    exact Nat.dvd_one.mp hd3
  have hcop_m2L : Nat.Coprime m (2 * L) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hn_pos : 1 ≤ n := by
      rw [← hm_eq]
      exact Nat.mul_pos hm_pos (Nat.mul_pos (by omega) (by omega))
    have hd1 : Nat.gcd m (2 * L) ∣ n := (Nat.gcd_dvd_left m (2 * L)).trans ⟨p * q, hm_eq.symm⟩
    have hd2 : Nat.gcd m (2 * L) ∣ n - 1 := (Nat.gcd_dvd_right m (2 * L)).trans h2L_dvd
    have hd3 : Nat.gcd m (2 * L) ∣ 1 := by
      have hsub : n - (n - 1) = 1 := by omega
      rw [← hsub]; exact Nat.dvd_sub hd1 hd2
    exact Nat.dvd_one.mp hd3
  have h2m_lt_Aq : 2 * m < A * q := by
    have h4p : (A * p - m) % 4 = 0 := by
      have hA4 : A % 4 = 1 := by omega
      have h1 : (A * p) % 4 = 3 := by rw [Nat.mul_mod, hA4, hp4]
      omega
    have hAp_le : A * p - m + 3 ≤ m := by omega
    by_contra hge
    have hAq_le : A * q - m ≤ m := by omega
    have h1 : (A * p - m) * (A * q - m) ≤ (m - 3) * m := by
      exact Nat.mul_le_mul (by omega) hAq_le
    have h2 : (m - 3) * m + 3 * m = m ^ 2 := by
      have h3m : 3 ≤ m := by omega
      calc (m - 3) * m + 3 * m = (m - 3 + 3) * m := by rw [← add_mul]
        _ = m * m := by rw [Nat.sub_add_cancel h3m]
        _ = m ^ 2 := by ring
    have hA_le_m2 : A ≤ m ^ 2 := by nlinarith only [hA_lt_m, hm_pos]
    omega
  have hnq_eq : n / q = m * p := by
    have h1 : n = m * p * q := by linarith [hm_eq, show m * (p * q) = m * p * q by ring]
    rw [h1, Nat.mul_div_cancel _ (by omega : 0 < q)]
  have hnp_eq : n / p = m * q := by
    have h1 : n = m * q * p := by linarith [hm_eq, show m * (p * q) = m * q * p by ring]
    rw [h1, Nat.mul_div_cancel _ (by omega : 0 < p)]
  rw [hnq_eq] at hpdiv_q
  rw [hnp_eq] at hpdiv_p
  obtain ⟨u, hu⟩ := hpdiv_q
  obtain ⟨t, ht⟩ := hpdiv_p
  have hmp_pos : 1 ≤ m * p := by nlinarith only [hm_pos, hp_ge7]
  have hmq_pos : 1 ≤ m * q := by nlinarith only [hm_pos, hp_ge7, hpq]
  have hmp : m * p = q * (q - 1) * u + 1 := by omega
  have hmq : m * q = p * (p - 1) * t + 1 := by omega
  have hm_pq : m * (p + q) = m * q + m * p := by ring
  have hAp_eq : A * p = m + (q - 1) * u := by
    have h1 : (A * p) * q = (m + (q - 1) * u) * q := by
      have hmul : A * (p * q) = m * q + q * (q - 1) * u := by linarith [hbal, hm_pq, hmp]
      calc (A * p) * q = A * (p * q) := by ring
        _ = m * q + q * (q - 1) * u := hmul
        _ = (m + (q - 1) * u) * q := by ring
    exact mul_right_cancel₀ (by omega : q ≠ 0) h1
  have hAq_eq : A * q = m + (p - 1) * t := by
    have h1 : (A * q) * p = (m + (p - 1) * t) * p := by
      have hmul : A * (p * q) = m * p + p * (p - 1) * t := by linarith [hbal, hm_pq, hmq]
      calc (A * q) * p = A * (p * q) := by ring
        _ = m * p + p * (p - 1) * t := hmul
        _ = (m + (p - 1) * t) * p := by ring
    exact mul_right_cancel₀ (by omega : p ≠ 0) h1
  have hq1_dvd : q - 1 ∣ A * p - m := ⟨u, by omega⟩
  have hp1_dvd : p - 1 ∣ A * q - m := ⟨t, by omega⟩
  have hu2 : u % 2 = 0 := by
    have h1 := congrArg (· % 4) hmp
    rw [Nat.mul_mod m p, hm4, hp4, Nat.add_mod, Nat.mul_mod (q * (q - 1)) u,
      Nat.mul_mod q (q - 1)] at h1
    have hq1_4 : (q - 1) % 4 = 2 := by omega
    rw [hq4, hq1_4] at h1
    omega
  have hu_pos : 0 < u := by
    by_contra h0
    have : u = 0 := by omega
    rw [this, mul_zero] at hAp_eq
    omega
  have hu_ge2 : 2 ≤ u := by omega
  have h2u_lt_A : 2 * u < A := by
    have hqu_lt_m : (q - 1) * u < m := by omega
    have hrew : 2 * u * (q - 1) = 2 * ((q - 1) * u) := by ring
    have h1 : 2 * u * (q - 1) < A * p := by linarith [hAp_eq, hqu_lt_m, hrew]
    have h2 : A * p ≤ A * (q - 1) := Nat.mul_le_mul_left A (by omega)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
  exact ⟨hcop_Am, hcop_m2L, hm_lt_Ap, h2m_lt_Aq, hhyp, hq1_dvd, hp1_dvd,
    ⟨u, t, hmp, hmq, hAp_eq, hAq_eq, hu_ge2, h2u_lt_A⟩⟩

private lemma cofactor_borwein_size_bounds {n m p q A u t : ℕ}
    (hm_pos : 0 < m) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hp_ge7 : 7 ≤ p) (hpq : p < q)
    (hm_eq : m * (p * q) = n) (hm_lt_Ap : m < A * p) (hAp_lt_2m : A * p < 2 * m)
    (hA8 : A % 8 = 1)
    (hmp : m * p = q * (q - 1) * u + 1)
    (hAp_eq : A * p = m + (q - 1) * u) (hAq_eq : A * q = m + (p - 1) * t)
    (hu_ge2 : 2 ≤ u) (h2u_lt_A : 2 * u < A) :
    2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 := by
  have hA_ge9 : 9 ≤ A := by omega
  have h2q_lt_m : 2 * q < m := by
    have h1 : 2 * (q * (q - 1)) ≤ u * (q * (q - 1)) := Nat.mul_le_mul_right _ hu_ge2
    have hlt : 2 * q * (q - 1) < m * p := by
      have : 2 * q * (q - 1) = 2 * (q * (q - 1)) := by ring
      have hrew : u * (q * (q - 1)) = q * (q - 1) * u := by ring
      linarith [hmp, h1, this, hrew]
    have h2 : m * p ≤ m * (q - 1) := Nat.mul_le_mul_left m (by omega)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt h2)
  have h8p_lt_3A2 : 8 * p < 3 * A ^ 2 := by
    let d := Nat.gcd (p - 1) (q - 1)
    let x := (p - 1) / d
    let y := (q - 1) / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hdx : d * x = p - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hdy : d * y = q - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hcop_xy : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hd_pos
    have hd_dvd_A1 : d ∣ A - 1 := by
      have hd_dvd_Z : (d : ℤ) ∣ (A : ℤ) - 1 := by
        have hdp : (d : ℤ) ∣ (p : ℤ) - 1 := by
          have h := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (p - 1) (q - 1))
          rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
        have hdq : (d : ℤ) ∣ (q : ℤ) - 1 := by
          have h := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (p - 1) (q - 1))
          rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h
        have hmpZ : (m : ℤ) * (p : ℤ) = (q : ℤ) * ((q : ℤ) - 1) * (u : ℤ) + 1 := by
          have h := hmp
          zify [show 1 ≤ q by omega] at h
          exact h
        have hApZ : (A : ℤ) * (p : ℤ) = (m : ℤ) + ((q : ℤ) - 1) * (u : ℤ) := by
          have h := hAp_eq
          zify [show 1 ≤ q by omega] at h
          exact h
        obtain ⟨ap, hap⟩ := hdp
        obtain ⟨aq, haq⟩ := hdq
        have hdm1 : (d : ℤ) ∣ (m : ℤ) - 1 := by
          refine ⟨(q : ℤ) * (u : ℤ) * aq - (m : ℤ) * ap, ?_⟩
          linear_combination hmpZ + (q : ℤ) * (u : ℤ) * haq - (m : ℤ) * hap
        obtain ⟨am, ham⟩ := hdm1
        refine ⟨(u : ℤ) * aq + am - (A : ℤ) * ap, ?_⟩
        linear_combination hApZ + (u : ℤ) * haq + ham - (A : ℤ) * hap
      have h1A : 1 ≤ A := by omega
      have hd_nat : (d : ℤ) ∣ ((A - 1 : ℕ) : ℤ) := by
        rwa [Nat.cast_sub h1A, Nat.cast_one]
      exact Int.natCast_dvd_natCast.mp hd_nat
    have hd_mod4 : d % 4 = 2 := by
      have h2d : 2 ∣ d := Nat.dvd_gcd (by omega) (by omega)
      have h4nd : ¬ (4 ∣ d) := fun h4 => by
        have : 4 ∣ p - 1 := h4.trans (Nat.gcd_dvd_left _ _)
        omega
      omega
    have h4d_dvd_A1 : 4 * d ∣ A - 1 := by
      have h8_A1 : 8 ∣ A - 1 := by omega
      obtain ⟨d', hd'⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
      obtain ⟨a', ha'⟩ := h8_A1
      have hd'_odd : d' % 2 = 1 := by omega
      have hd'_dvd : d' ∣ 4 * a' := by
        obtain ⟨c, hc⟩ := hd_dvd_A1
        rw [hd', ha'] at hc
        exact ⟨c, by linarith⟩
      have hcop4 : Nat.Coprime d' 4 := by
        rw [Nat.coprime_comm]
        exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd'_odd)).pow_left 2
      have hd'_dvd_a' : d' ∣ a' := hcop4.dvd_of_dvd_mul_left hd'_dvd
      obtain ⟨c, hc⟩ := hd'_dvd_a'
      refine ⟨c, ?_⟩
      rw [ha', hd', hc]; ring
    have h4d_le : 4 * d ≤ A - 1 := Nat.le_of_dvd (by omega) h4d_dvd_A1
    have hdiff_eq : (A + u) * (q - 1) = (A + t) * (p - 1) := by
      have hAp_Z : (A : ℤ) * (p : ℤ) = (m : ℤ) + ((q : ℤ) - 1) * (u : ℤ) := by
        have h := hAp_eq
        zify [show 1 ≤ q by omega] at h
        exact h
      have hAq_Z : (A : ℤ) * (q : ℤ) = (m : ℤ) + ((p : ℤ) - 1) * (t : ℤ) := by
        have h := hAq_eq
        zify [show 1 ≤ p by omega] at h
        exact h
      have hZ : ((A + u : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) = ((A + t : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) := by
        zify [show 1 ≤ q by omega, show 1 ≤ p by omega]
        linear_combination hAq_Z - hAp_Z
      exact_mod_cast hZ
    have hxy_eq : d * ((A + u) * y) = d * ((A + t) * x) := by
      calc d * ((A + u) * y) = (A + u) * (d * y) := by ring
        _ = (A + u) * (q - 1) := by rw [hdy]
        _ = (A + t) * (p - 1) := hdiff_eq
        _ = (A + t) * (d * x) := by rw [hdx]
        _ = d * ((A + t) * x) := by ring
    have hxy_cancel : (A + u) * y = (A + t) * x := mul_left_cancel₀ hd_pos.ne' hxy_eq
    have hx_dvd : x ∣ A + u := hcop_xy.dvd_of_dvd_mul_right ⟨A + t, by linarith [hxy_cancel]⟩
    have hx_le : x ≤ A + u := Nat.le_of_dvd (by omega) hx_dvd
    have h2x_lt : 2 * x < 3 * A := by omega
    have h8p1 : 8 * (p - 1) < (A - 1) * (3 * A) := by
      calc 8 * (p - 1) = (4 * d) * (2 * x) := by rw [← hdx]; ring
        _ ≤ (A - 1) * (2 * x) := Nat.mul_le_mul_right _ h4d_le
        _ < (A - 1) * (3 * A) := Nat.mul_lt_mul_of_pos_left h2x_lt (by omega)
    have hA_sub : (A - 1) * (3 * A) + 3 * A = 3 * A ^ 2 := by
      have h1A : 1 ≤ A := by omega
      calc (A - 1) * (3 * A) + 3 * A = (A - 1 + 1) * (3 * A) := by rw [add_mul, one_mul]
        _ = A * (3 * A) := by rw [Nat.sub_add_cancel h1A]
        _ = 3 * A ^ 2 := by ring
    have h8p_sub : 8 * (p - 1) + 8 = 8 * p := by
      have hp1 : 1 ≤ p := by omega
      calc 8 * (p - 1) + 8 = 8 * (p - 1 + 1) := by ring
        _ = 8 * p := by rw [Nat.sub_add_cancel hp1]
    linarith only [h8p1, hA_sub, h8p_sub, hA_ge9]
  have h8m_lt_3A3 : 8 * m < 3 * A ^ 3 := by
    have h1 : 8 * (A * p) < A * (3 * A ^ 2) := by
      have := Nat.mul_lt_mul_of_pos_left h8p_lt_3A2 (by omega : 0 < A)
      linarith [show A * (8 * p) = 8 * (A * p) by ring]
    have h2 : A * (3 * A ^ 2) = 3 * A ^ 3 := by ring
    linarith [hm_lt_Ap, h1, h2]
  have h32n_lt_A8 : 32 * n < A ^ 8 := by
    have h1024 : 1024 * n < 27 * A ^ 8 := by
      calc 1024 * n = 1024 * (m * (p * q)) := by rw [hm_eq]
        _ = (8 * m) * (8 * p) * (8 * (2 * q)) := by ring
        _ < (3 * A ^ 3) * (3 * A ^ 2) * (3 * A ^ 3) := by
            have h16q : 8 * (2 * q) < 3 * A ^ 3 := by linarith [h2q_lt_m, h8m_lt_3A3]
            have h1 := mul_lt_mul'' h8m_lt_3A3 h8p_lt_3A2 (Nat.zero_le _) (Nat.zero_le _)
            exact mul_lt_mul'' h1 h16q (Nat.zero_le _) (Nat.zero_le _)
        _ = 27 * A ^ 8 := by ring
    have h27 : 27 * A ^ 8 ≤ 32 * A ^ 8 := Nat.mul_le_mul_right _ (by decide)
    have h1 : 32 * (32 * n) < 32 * A ^ 8 := by linarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hdiff_bound : 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 := by
    let s := (q - p) / 2
    have h2s : 2 * s = q - p := by dsimp only [s]; omega
    have h2s_lt : 2 * s < q := by omega
    have h4s2 : 4 * s ^ 2 < q ^ 2 := by nlinarith only [h2s_lt]
    have h3q2 : 3 * q ^ 2 < 2 * (m * p) := by
      have h1 : 3 * q < 4 * (q - 1) := by omega
      have h2 : 3 * q ^ 2 < 4 * q * (q - 1) := by
        have := Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < q)
        linarith [show q * (3 * q) = 3 * q ^ 2 by ring, show q * (4 * (q - 1)) = 4 * q * (q - 1) by ring]
      have h3 : 4 * q * (q - 1) ≤ 2 * (q * (q - 1) * u) := by
        have := Nat.mul_le_mul_right (q * (q - 1)) hu_ge2
        linarith [show 2 * (2 * (q * (q - 1))) = 4 * q * (q - 1) by ring,
          show 2 * (u * (q * (q - 1))) = 2 * (q * (q - 1) * u) by ring]
      omega
    have h12 : 12 * A * p * s ^ 2 < 4 * m ^ 2 * p := by
      have hAp_pos : 0 < 3 * A * p := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      calc 12 * A * p * s ^ 2 = 3 * A * p * (4 * s ^ 2) := by ring
        _ < 3 * A * p * q ^ 2 := Nat.mul_lt_mul_of_pos_left h4s2 hAp_pos
        _ = A * p * (3 * q ^ 2) := by ring
        _ < A * p * (2 * (m * p)) := Nat.mul_lt_mul_of_pos_left h3q2 (Nat.mul_pos (by omega) (by omega))
        _ = (A * p) * (2 * m * p) := by ring
        _ < (2 * m) * (2 * m * p) := Nat.mul_lt_mul_of_pos_right hAp_lt_2m (Nat.mul_pos (Nat.mul_pos (by decide) hm_pos) (by omega))
        _ = 4 * m ^ 2 * p := by ring
    have hcancel : (3 * A * s ^ 2) * (4 * p) < m ^ 2 * (4 * p) := by linarith
    exact Nat.lt_of_mul_lt_mul_right hcancel
  exact ⟨h2q_lt_m, h8p_lt_3A2, h8m_lt_3A3, h32n_lt_A8, hdiff_bound⟩

private lemma cofactor_borwein_bounds {n m p q A L : ℕ}
    (hm_pos : 0 < m) (hm4 : m % 4 = 3) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hp_ge7 : 7 ≤ p) (hpq : p < q)
    (hm_eq : m * (p * q) = n) (hbal : A * (p * q) + 1 = m * (p + q))
    (hAp_lt_2m : A * p < 2 * m) (hA_lt_m : A < m) (hA8 : A % 8 = 1)
    (h2L_dvd : 2 * L ∣ n - 1)
    (hpdiv_p : p * (p - 1) ∣ n / p - 1) (hpdiv_q : q * (q - 1) ∣ n / q - 1) :
    Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 := by
  have ⟨hcop_Am, hcop_m2L, hm_lt_Ap, h2m_lt_Aq, hhyp, hq1_dvd, hp1_dvd,
    u, t, hmp, _, hAp_eq, hAq_eq, hu_ge2, h2u_lt_A⟩ :=
    cofactor_coprime_div_bounds hm_pos hm4 hp4 hq4 hp_ge7 hpq hm_eq hbal hAp_lt_2m hA_lt_m hA8
      h2L_dvd hpdiv_p hpdiv_q
  have ⟨h2q_lt_m, h8p_lt_3A2, h8m_lt_3A3, h32n_lt_A8, hdiff_bound⟩ :=
    cofactor_borwein_size_bounds hm_pos hp4 hq4 hp_ge7 hpq hm_eq hm_lt_Ap hAp_lt_2m hA8
      hmp hAp_eq hAq_eq hu_ge2 h2u_lt_A
  exact ⟨hcop_Am, hcop_m2L, hm_lt_Ap, h2m_lt_Aq, hhyp, hq1_dvd, hp1_dvd,
    h2q_lt_m, h8p_lt_3A2, h8m_lt_3A3, h32n_lt_A8, hdiff_bound⟩

private lemma ten_pow_card_lt_n_ge7 {n : ℕ} (hsqf : Squarefree n) (hn0 : n ≠ 0)
    (hpf : ∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3) (hcard3 : 3 ≤ n.primeFactors.card) :
    10 ^ n.primeFactors.card < n := by
  have hprod_eq : ∏ r ∈ n.primeFactors, r = n := prod_pf_of_sqf hsqf hn0
  suffices h : 10 ^ n.primeFactors.card < ∏ r ∈ n.primeFactors, r by rwa [hprod_eq] at h
  by_cases h7 : 7 ∈ n.primeFactors
  · let S := n.primeFactors.erase 7
    have hS_card : S.card = n.primeFactors.card - 1 := Finset.card_erase_of_mem h7
    have hS_ge2 : 2 ≤ S.card := by omega
    have hS_ge11 : ∀ r ∈ S, 11 ≤ r := fun r hr => by
      have hr' := Finset.mem_of_mem_erase hr
      have hne7 : r ≠ 7 := (Finset.mem_erase.mp hr).1
      have ⟨h7r, h4r⟩ := hpf r hr'
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase a
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem ha
    have hS'_pos : 0 < S'.card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hS'_pos
    have ha_ge11 : 11 ≤ a := hS_ge11 a ha
    have hb_ge11 : 11 ≤ b := hS_ge11 b (Finset.mem_of_mem_erase hb)
    have hab : a ≠ b := ((Finset.mem_erase.mp hb).1).symm
    have hab_ge : 11 * 19 ≤ a * b := by
      have ha4 := (hpf a (Finset.mem_of_mem_erase ha)).2
      have hb4 := (hpf b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))).2
      have ha_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ha)
      have hb_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
      have ha_ne15 : a ≠ 15 := fun h => by rw [h] at ha_pr; exact absurd ha_pr (by decide)
      have hb_ne15 : b ≠ 15 := fun h => by rw [h] at hb_pr; exact absurd hb_pr (by decide)
      by_cases ha11 : a = 11
      · have hb19 : 19 ≤ b := by omega
        nlinarith only [ha11, hb19]
      · have ha19 : 19 ≤ a := by omega
        nlinarith only [ha19, hb_ge11]
    let S'' := S'.erase b
    have hS''_card : S''.card = n.primeFactors.card - 3 := by
      have : S''.card = S'.card - 1 := Finset.card_erase_of_mem hb
      omega
    have hprod_S'' : 10 ^ S''.card ≤ ∏ r ∈ S'', r := by
      calc 10 ^ S''.card = ∏ _r ∈ S'', 10 := by rw [Finset.prod_const]
        _ ≤ ∏ r ∈ S'', r := Finset.prod_le_prod' fun r hr => by
            have := hS_ge11 r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
            omega
    have hprod_split : ∏ r ∈ n.primeFactors, r = 7 * a * b * ∏ r ∈ S'', r := by
      rw [← Finset.mul_prod_erase n.primeFactors _ h7]
      change 7 * ∏ r ∈ S, r = _
      rw [← Finset.mul_prod_erase S _ ha]
      change 7 * (a * ∏ r ∈ S', r) = _
      rw [← Finset.mul_prod_erase S' _ hb]
      change 7 * (a * (b * ∏ r ∈ S'', r)) = _
      ring
    have hpow_split : 10 ^ n.primeFactors.card = 1000 * 10 ^ S''.card := by
      have h1 : n.primeFactors.card = 3 + S''.card := by omega
      rw [h1, pow_add]; norm_num
    rw [hprod_split, hpow_split]
    have h7ab : 1000 < 7 * a * b := by nlinarith only [hab_ge]
    have hpos : 0 < 10 ^ S''.card := by positivity
    calc 1000 * 10 ^ S''.card < (7 * a * b) * 10 ^ S''.card := Nat.mul_lt_mul_of_pos_right h7ab hpos
      _ ≤ (7 * a * b) * ∏ r ∈ S'', r := Nat.mul_le_mul_left _ hprod_S''
  · have hge11 : ∀ r ∈ n.primeFactors, 11 ≤ r := fun r hr => by
      have hne7 : r ≠ 7 := fun h => h7 (h ▸ hr)
      have ⟨h7r, h4r⟩ := hpf r hr
      omega
    have hprod_ge11 : 11 ^ n.primeFactors.card ≤ ∏ r ∈ n.primeFactors, r := by
      calc 11 ^ n.primeFactors.card = ∏ _r ∈ n.primeFactors, 11 := by rw [Finset.prod_const]
        _ ≤ ∏ r ∈ n.primeFactors, r := Finset.prod_le_prod' hge11
    have h10_lt_11 : 10 ^ n.primeFactors.card < 11 ^ n.primeFactors.card :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    exact lt_of_lt_of_le h10_lt_11 hprod_ge11

private lemma ten_pow_card_lt_L_odd {L : ℕ} (hL0 : L ≠ 0) (hn2 : ¬ (2 ∣ L))
    (hcard42 : 42 ≤ L.primeFactors.card) :
    10 ^ L.primeFactors.card < L := by
  have hprod_le : ∏ r ∈ L.primeFactors, r ≤ L := by
    have hgen : ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ r ∣ L) → (∏ r ∈ S, r) ∣ L := by
      intro S
      refine Finset.induction_on S (fun _ => by simp) ?_
      intro a s ha ih hS
      rw [Finset.prod_insert ha]
      obtain ⟨ha_pr, ha_dvd⟩ := hS a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ r ∈ s, r) ∣ L := ih fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime a (∏ r ∈ s, r) :=
        Nat.Coprime.prod_right fun r hr =>
          (Nat.coprime_primes ha_pr (hS r (Finset.mem_insert_of_mem hr)).1).mpr (fun h => ha (h ▸ hr))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hL0)
      (hgen L.primeFactors fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr⟩)
  let T := L.primeFactors.filter (fun r => r < 11)
  let S := L.primeFactors.filter (fun r => 11 ≤ r)
  have hdisj : Disjoint T S := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : T ∪ S = L.primeFactors := by
    ext r
    simp only [T, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : r < 11
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hT_sub : T ⊆ ({3, 5, 7} : Finset ℕ) := fun r hr => by
    simp only [T, Finset.mem_filter] at hr
    have hpr : r.Prime := Nat.prime_of_mem_primeFactors hr.1
    have hdvd : r ∣ L := Nat.dvd_of_mem_primeFactors hr.1
    have hr2 : r ≠ 2 := fun h => hn2 (h ▸ hdvd)
    have hge2 : 2 ≤ r := hpr.two_le
    have hlt11 : r < 11 := hr.2
    interval_cases r <;> first | exact absurd hpr (by decide) | exact absurd rfl hr2 | decide
  have hT_card_le : T.card ≤ 3 :=
    (Finset.card_le_card hT_sub).trans (by decide)
  have hcard_eq : T.card + S.card = L.primeFactors.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS_ge38 : 38 ≤ S.card := by omega
  have hT_prod_ge : 3 ^ T.card ≤ ∏ r ∈ T, r := by
    calc 3 ^ T.card = ∏ _r ∈ T, 3 := by rw [Finset.prod_const]
      _ ≤ ∏ r ∈ T, r := Finset.prod_le_prod' fun r hr => by
          have hmem := hT_sub hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl <;> omega
  have hS_prod_ge : 11 ^ S.card ≤ ∏ r ∈ S, r := by
    calc 11 ^ S.card = ∏ _r ∈ S, 11 := by rw [Finset.prod_const]
      _ ≤ ∏ r ∈ S, r := Finset.prod_le_prod' fun r hr => (Finset.mem_filter.mp hr).2
  have hprod_split : ∏ r ∈ L.primeFactors, r = (∏ r ∈ T, r) * (∏ r ∈ S, r) := by
    rw [← hunion, Finset.prod_union hdisj]
  have hpow_lt : 10 ^ L.primeFactors.card < 3 ^ T.card * 11 ^ S.card := by
    rw [← hcard_eq, pow_add]
    have h1 : 10 ^ T.card * 10 ^ 38 < 3 ^ T.card * 11 ^ 38 := by
      have hT3 : T.card ≤ 3 := hT_card_le
      interval_cases htc : T.card <;> norm_num
    have h2 : 10 ^ S.card = 10 ^ 38 * 10 ^ (S.card - 38) := by
      rw [← pow_add, show 38 + (S.card - 38) = S.card by omega]
    have h3 : 11 ^ S.card = 11 ^ 38 * 11 ^ (S.card - 38) := by
      rw [← pow_add, show 38 + (S.card - 38) = S.card by omega]
    rw [h2, h3]
    have h4 : 10 ^ (S.card - 38) ≤ 11 ^ (S.card - 38) := Nat.pow_le_pow_left (by decide) _
    have h5 : 0 < 10 ^ (S.card - 38) := by positivity
    calc 10 ^ T.card * (10 ^ 38 * 10 ^ (S.card - 38))
        = (10 ^ T.card * 10 ^ 38) * 10 ^ (S.card - 38) := by ring
      _ < (3 ^ T.card * 11 ^ 38) * 10 ^ (S.card - 38) := Nat.mul_lt_mul_of_pos_right h1 h5
      _ ≤ (3 ^ T.card * 11 ^ 38) * 11 ^ (S.card - 38) := Nat.mul_le_mul_left _ h4
      _ = 3 ^ T.card * (11 ^ 38 * 11 ^ (S.card - 38)) := by ring
  have hmul_le : 3 ^ T.card * 11 ^ S.card ≤ (∏ r ∈ T, r) * (∏ r ∈ S, r) :=
    Nat.mul_le_mul hT_prod_ge hS_prod_ge
  omega


/- ## Section 3: Self-contained Selberg Lambda^2 sieve (alpha = 1/4, X0 = 10^40) -/

private lemma sqf_coprime_div {u r : ℕ} (hu : Squarefree u) (hr : r ∣ u) :
    Nat.Coprime r (u / r) := by
  by_contra hnc
  have hg1 : Nat.gcd r (u / r) ≠ 1 := hnc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
  have hpr : p ∣ r := hpg.trans (Nat.gcd_dvd_left r (u / r))
  have hpq : p ∣ u / r := hpg.trans (Nat.gcd_dvd_right r (u / r))
  have hpp : p * p ∣ r * (u / r) := mul_dvd_mul hpr hpq
  rw [Nat.mul_div_cancel' hr] at hpp
  exact hp.ne_one (Nat.isUnit_iff.mp (hu p hpp))

private lemma sum_inv_totient_divisors {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    ∑ t ∈ d.divisors, (1 / (t.totient : ℝ)) = (d : ℝ) / (d.totient : ℝ) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hdt_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
  rw [eq_div_iff hdt_pos.ne']
  have hterm : ∀ t ∈ d.divisors, (1 / (t.totient : ℝ)) * (d.totient : ℝ) = ((d / t).totient : ℝ) := by
    intro t ht
    obtain ⟨htd, _⟩ := Nat.mem_divisors.mp ht
    have hcop : Nat.Coprime t (d / t) := sqf_coprime_div hd htd
    have hmul : d.totient = t.totient * (d / t).totient := by
      conv_lhs => rw [← Nat.mul_div_cancel' htd]
      exact Nat.totient_mul hcop
    have hpos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, zero_dvd_iff] at htd
      exact hd0 htd
    have htt : (0 : ℝ) < (t.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hpos)
    rw [hmul, Nat.cast_mul, one_div, inv_mul_cancel_left₀ htt.ne']
  rw [Finset.sum_mul, Finset.sum_congr rfl hterm]
  have hbij : ∑ t ∈ d.divisors, ((d / t).totient : ℝ) = ∑ u ∈ d.divisors, (u.totient : ℝ) := by
    refine Finset.sum_bij (fun t _ => d / t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htd, _⟩ := Nat.mem_divisors.mp ht
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd htd, hd0⟩
    · intro t1 ht1 t2 ht2 heq
      obtain ⟨h1, _⟩ := Nat.mem_divisors.mp ht1
      obtain ⟨h2, _⟩ := Nat.mem_divisors.mp ht2
      calc t1 = t1 * (d / t1) / (d / t1) := by
            rw [Nat.mul_div_cancel _ (Nat.div_pos (Nat.le_of_dvd hd_pos h1)
              (Nat.pos_of_ne_zero (fun h => hd0 (zero_dvd_iff.mp (h ▸ h1)))))]
        _ = d / (d / t1) := by rw [Nat.mul_div_cancel' h1]
        _ = d / (d / t2) := by rw [heq]
        _ = t2 := Nat.div_div_self h2 hd0
    · intro u hu
      obtain ⟨hud, _⟩ := Nat.mem_divisors.mp hu
      exact ⟨d / u, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hud, hd0⟩, Nat.div_div_self hud hd0⟩
    · intro _ _; rfl
  rw [hbij]
  exact_mod_cast Nat.sum_totient d

private lemma primeFactors_mul_prime {r p : ℕ} (hr0 : r ≠ 0) (hp : p.Prime) (_hpr : ¬ p ∣ r) :
    (p * r).primeFactors = insert p r.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hr0, hp.primeFactors, Finset.singleton_union]

private lemma sum_mu_divisors_sqf {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0) :
    ∑ r ∈ u.divisors, (-1 : ℝ) ^ r.primeFactors.card = if u = 1 then 1 else 0 := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases hu1 : u = 1
    · subst hu1; simp
    · rw [if_neg hu1]
      have hu_gt : 1 < u := by omega
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu_gt.ne'
      let r0 := u / p
      have hpr0 : r0 ≠ 0 := fun h => by
        have := Nat.mul_div_cancel' hpu
        rw [show u / p = r0 from rfl, h, mul_zero] at this
        exact hu0 this.symm
      have hp_ndvd : ¬ p ∣ r0 := fun hd => hp.ne_one (Nat.isUnit_iff.mp (hu p (by
        have := Nat.mul_dvd_mul_left p hd
        rwa [Nat.mul_div_cancel' hpu] at this)))
      have hu_eq : u = p * r0 := (Nat.mul_div_cancel' hpu).symm
      have hdiv_split : u.divisors = r0.divisors ∪ r0.divisors.image (fun d => p * d) := by
        ext d
        simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨hdu, _⟩
          by_cases hpd : p ∣ d
          · right
            refine ⟨d / p, ⟨?_, hpr0⟩, Nat.mul_div_cancel' hpd⟩
            have hdiv : p * (d / p) ∣ p * r0 := by rw [Nat.mul_div_cancel' hpd, ← hu_eq]; exact hdu
            exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv
          · left
            refine ⟨?_, hpr0⟩
            have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
            exact hcop.dvd_of_dvd_mul_left (hu_eq ▸ hdu)
        · rintro (⟨hdr, _⟩ | ⟨d, ⟨hdr, _⟩, rfl⟩)
          · exact ⟨hdr.trans (Nat.div_dvd_of_dvd hpu), hu0⟩
          · rw [hu_eq]
            exact ⟨mul_dvd_mul_left p hdr, mul_ne_zero hp.ne_zero hpr0⟩
      have hdisj : Disjoint r0.divisors (r0.divisors.image (fun d => p * d)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rcases Finset.mem_image.mp hd2 with ⟨d0, _, rfl⟩
        rw [Nat.mem_divisors] at hd1
        exact hp_ndvd ((dvd_mul_right p d0).trans hd1.1)
      have hinj : ∀ d1 ∈ r0.divisors, ∀ d2 ∈ r0.divisors, p * d1 = p * d2 → d1 = d2 :=
        fun d1 _ d2 _ heq => mul_left_cancel₀ hp.ne_zero heq
      have hterm : ∀ d ∈ r0.divisors,
          (-1 : ℝ) ^ (p * d).primeFactors.card = - (-1 : ℝ) ^ d.primeFactors.card := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hpr0 hd.1
        have hndvd_d : ¬ p ∣ d := fun hpd => hp_ndvd (hpd.trans hd.1)
        rw [primeFactors_mul_prime hd0 hp hndvd_d]
        have hp_not_mem : p ∉ d.primeFactors := fun h =>
          hndvd_d (Nat.dvd_of_mem_primeFactors h)
        rw [Finset.card_insert_of_notMem hp_not_mem, pow_succ]
        ring
      rw [hdiv_split, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      ring

private lemma coprime_60_iff_30 (m : ℕ) : Nat.Coprime m 60 ↔ Nat.Coprime m 30 := by
  constructor
  · intro h; exact h.coprime_dvd_right (by decide : 30 ∣ 60)
  · intro h
    have h2 : Nat.Coprime m 2 := h.coprime_dvd_right (by decide : 2 ∣ 30)
    simpa [show (60 : ℕ) = 30 * 2 by decide] using h.mul_right h2

private lemma block_count_mod60_dvd (X m r : ℕ) (hm1 : 1 ≤ m) (hm30 : Nat.Coprime m 30)
    (hr : r < 60) :
    X / (60 * m) ≤ ((Finset.Icc 1 X).filter (fun n => n % 60 = r ∧ m ∣ n)).card ∧
    ((Finset.Icc 1 X).filter (fun n => n % 60 = r ∧ m ∣ n)).card ≤ X / (60 * m) + 1 := by
  have hm60 : Nat.Coprime m 60 := (coprime_60_iff_30 m).mpr hm30
  have hm60' : Nat.Coprime 60 m := hm60.symm
  let cr := Nat.chineseRemainder hm60' r 0
  let a0 := cr.val % (60 * m)
  have hMpos : 0 < 60 * m := by positivity
  have ha0_lt : a0 < 60 * m := Nat.mod_lt _ hMpos
  have ha0_mod60 : a0 % 60 = r := by
    have h1 : cr.val % 60 = r % 60 := cr.2.1
    change (cr.val % (60 * m)) % 60 = r
    rw [Nat.mod_mod_of_dvd cr.val (dvd_mul_right 60 m), h1, Nat.mod_eq_of_lt hr]
  have ha0_dvdm : m ∣ a0 := by
    have h1 : cr.val % m = 0 % m := cr.2.2
    rw [Nat.dvd_iff_mod_eq_zero]
    change (cr.val % (60 * m)) % m = 0
    rw [Nat.mod_mod_of_dvd cr.val (dvd_mul_left m 60), h1, Nat.zero_mod]
  have hiff : ∀ n : ℕ, (n % 60 = r ∧ m ∣ n) ↔ n % (60 * m) = a0 := fun n => by
    constructor
    · rintro ⟨hn60, hnm⟩
      have hmod60 : n ≡ a0 [MOD 60] := by change n % 60 = a0 % 60; rw [hn60, ha0_mod60]
      have hmodm : n ≡ a0 [MOD m] := by
        change n % m = a0 % m
        rw [Nat.mod_eq_zero_of_dvd hnm, Nat.mod_eq_zero_of_dvd ha0_dvdm]
      have hmodM : n ≡ a0 [MOD 60 * m] := (Nat.modEq_and_modEq_iff_modEq_mul hm60').mp ⟨hmod60, hmodm⟩
      change n % (60 * m) = a0 % (60 * m) at hmodM
      rwa [Nat.mod_eq_of_lt ha0_lt] at hmodM
    · intro hM
      refine ⟨?_, ?_⟩
      · have : n % 60 = (n % (60 * m)) % 60 := (Nat.mod_mod_of_dvd _ (dvd_mul_right 60 m)).symm
        rw [this, hM, ha0_mod60]
      · have hmodm : n % m = (n % (60 * m)) % m := (Nat.mod_mod_of_dvd _ (dvd_mul_left m 60)).symm
        rw [Nat.dvd_iff_mod_eq_zero, hmodm, hM]
        exact Nat.mod_eq_zero_of_dvd ha0_dvdm
  let B := (Finset.Icc 1 X).filter (fun n => n % 60 = r ∧ m ∣ n)
  let Q := X / (60 * m)
  constructor
  · have hlower_fn : Finset.image (fun q => q * (60 * m) + if a0 = 0 then (60 * m) else a0)
        (Finset.range Q) ⊆ B := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
      rw [Finset.mem_range] at hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, (hiff _).mpr ?_⟩
      · by_cases ha : a0 = 0
        · simp [ha]; omega
        · simp [ha]; omega
      · have hqX : (q + 1) * (60 * m) ≤ Q * (60 * m) := Nat.mul_le_mul_right _ hq
        have hQX : Q * (60 * m) ≤ X := Nat.div_mul_le_self X (60 * m)
        by_cases ha : a0 = 0
        · simp [ha]
          linarith [add_one_mul q (60 * m), hqX, hQX]
        · simp [ha]
          have ha_le : a0 ≤ 60 * m := ha0_lt.le
          linarith [add_one_mul q (60 * m), hqX, hQX, ha_le]
      · by_cases ha : a0 = 0
        · simp [ha]
        · simp [ha, Nat.add_mod, Nat.mod_eq_of_lt ha0_lt]
    have hinj : Function.Injective (fun q => q * (60 * m) + if a0 = 0 then (60 * m) else a0) := by
      intro q1 q2 heq
      exact mul_right_cancel₀ hMpos.ne' (Nat.add_right_cancel heq)
    calc Q = (Finset.range Q).card := (Finset.card_range Q).symm
      _ = ((Finset.range Q).image _).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ B.card := Finset.card_le_card hlower_fn
  · have himg : B.image (fun n => (n - 1) / (60 * m)) ⊆ Finset.range (Q + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      have : (n - 1) / (60 * m) ≤ X / (60 * m) := Nat.div_le_div_right (by omega)
      omega
    have hinj : ∀ n1 ∈ B, ∀ n2 ∈ B, (n1 - 1) / (60 * m) = (n2 - 1) / (60 * m) → n1 = n2 := by
      intro n1 hn1 n2 hn2 heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      have hm1' := (hiff n1).mp hn1.2
      have hm2' := (hiff n2).mp hn2.2
      by_cases ha : a0 = 0
      · have hd1 : (60 * m) ∣ n1 := Nat.dvd_of_mod_eq_zero (by rwa [ha] at hm1')
        have hd2 : (60 * m) ∣ n2 := Nat.dvd_of_mod_eq_zero (by rwa [ha] at hm2')
        obtain ⟨k1, hk1⟩ := hd1
        obtain ⟨k2, hk2⟩ := hd2
        have hk1_pos : 1 ≤ k1 := by
          by_contra hk; have : k1 = 0 := by omega
          rw [this, mul_zero] at hk1; omega
        have hk2_pos : 1 ≤ k2 := by
          by_contra hk; have : k2 = 0 := by omega
          rw [this, mul_zero] at hk2; omega
        have hq1 : (n1 - 1) / (60 * m) = k1 - 1 := by
          rw [hk1]
          have hsub : 60 * m * k1 - 1 = (60 * m) * (k1 - 1) + (60 * m - 1) := by
            conv_lhs => rw [show k1 = (k1 - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
          rw [hsub, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega)]; ring
        have hq2 : (n2 - 1) / (60 * m) = k2 - 1 := by
          rw [hk2]
          have hsub : 60 * m * k2 - 1 = (60 * m) * (k2 - 1) + (60 * m - 1) := by
            conv_lhs => rw [show k2 = (k2 - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
          rw [hsub, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega)]; ring
        rw [hq1, hq2] at heq
        have hk : k1 = k2 := by omega
        rw [hk1, hk2, hk]
      · have h1pos : 1 ≤ a0 := by omega
        have hn1_eq : n1 = (60 * m) * (n1 / (60 * m)) + a0 := by
          rw [← hm1']; exact (Nat.div_add_mod n1 (60 * m)).symm
        have hn2_eq : n2 = (60 * m) * (n2 / (60 * m)) + a0 := by
          rw [← hm2']; exact (Nat.div_add_mod n2 (60 * m)).symm
        have hdiv0 : (a0 - 1) / (60 * m) = 0 := Nat.div_eq_of_lt (by omega)
        have hq1 : (n1 - 1) / (60 * m) = n1 / (60 * m) := by
          have hsub : n1 - 1 = (60 * m) * (n1 / (60 * m)) + (a0 - 1) := by
            conv_lhs => rw [hn1_eq]
            omega
          rw [hsub, Nat.mul_add_div hMpos, hdiv0]; ring
        have hq2 : (n2 - 1) / (60 * m) = n2 / (60 * m) := by
          have hsub : n2 - 1 = (60 * m) * (n2 / (60 * m)) + (a0 - 1) := by
            conv_lhs => rw [hn2_eq]
            omega
          rw [hsub, Nat.mul_add_div hMpos, hdiv0]; ring
        rw [hq1, hq2] at heq
        rw [hn1_eq, hn2_eq, heq]
    calc B.card = (B.image (fun n => (n - 1) / (60 * m))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Q + 1)).card := Finset.card_le_card himg
      _ = Q + 1 := Finset.card_range (Q + 1)

private lemma block_count_mod60_err (R : Finset ℕ) (hR : ∀ r ∈ R, r < 60)
    (X m : ℕ) (hm1 : 1 ≤ m) (hm30 : Nat.Coprime m 30) :
    |(((Finset.Icc 1 X).filter (fun n => n % 60 ∈ R ∧ m ∣ n)).card : ℝ) -
      (R.card : ℝ) * (X : ℝ) / (60 * (m : ℝ))| ≤ (R.card : ℝ) := by
  let A := Finset.Icc 1 X
  let F : ℕ → Finset ℕ := fun r => A.filter (fun n => n % 60 = r ∧ m ∣ n)
  let B := A.filter (fun n => n % 60 ∈ R ∧ m ∣ n)
  have hB : B = R.biUnion F := by
    ext n
    simp only [B, F, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hnA, hnR, hmd⟩
      exact ⟨n % 60, hnR, hnA, rfl, hmd⟩
    · rintro ⟨r, hrR, hnA, rfl, hmd⟩
      exact ⟨hnA, hrR, hmd⟩
  have hdisj : Set.PairwiseDisjoint (R : Set ℕ) F := by
    intro r1 _ r2 _ hne
    exact Finset.disjoint_filter.mpr fun n _ h1 h2 => hne (h1.1.symm.trans h2.1)
  have hcard : B.card = ∑ r ∈ R, (F r).card := by
    rw [hB, Finset.card_biUnion hdisj]
  have herr : ∀ r ∈ R, |((F r).card : ℝ) - (X : ℝ) / (60 * (m : ℝ))| ≤ 1 := fun r hr => by
    obtain ⟨hl, hu⟩ := block_count_mod60_dvd X m r hm1 hm30 (hR r hr)
    have hMpos : 0 < 60 * m := by omega
    have hq1 : (X / (60 * m) : ℕ) * (60 * m) ≤ X := Nat.div_mul_le_self X (60 * m)
    have hq2 : X < (X / (60 * m) + 1) * (60 * m) := by linarith [Nat.lt_mul_div_succ X hMpos]
    have hq1R : ((X / (60 * m) : ℕ) : ℝ) * (60 * (m : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hq1
    have hq2R : (X : ℝ) < (((X / (60 * m) : ℕ) : ℝ) + 1) * (60 * (m : ℝ)) := by exact_mod_cast hq2
    have hdiv_lo : (X : ℝ) / (60 * (m : ℝ)) - 1 < ((X / (60 * m) : ℕ) : ℝ) := by
      have : (X : ℝ) / (60 * (m : ℝ)) < ((X / (60 * m) : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity)).mpr hq2R
      linarith
    have hdiv_hi : ((X / (60 * m) : ℕ) : ℝ) ≤ (X : ℝ) / (60 * (m : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr hq1R
    have hlR : ((X / (60 * m) : ℕ) : ℝ) ≤ ((F r).card : ℝ) := by exact_mod_cast hl
    have huR : ((F r).card : ℝ) ≤ ((X / (60 * m) : ℕ) : ℝ) + 1 := by exact_mod_cast hu
    rw [abs_le]
    constructor <;> linarith
  have hcast : (B.card : ℝ) - (R.card : ℝ) * (X : ℝ) / (60 * (m : ℝ)) =
      ∑ r ∈ R, (((F r).card : ℝ) - (X : ℝ) / (60 * (m : ℝ))) := by
    rw [hcard, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcast]
  calc |∑ r ∈ R, (((F r).card : ℝ) - (X : ℝ) / (60 * (m : ℝ)))|
      ≤ ∑ r ∈ R, |((F r).card : ℝ) - (X : ℝ) / (60 * (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := Finset.sum_le_sum herr
    _ = (R.card : ℝ) := by simp

private lemma selberg_pi60_le (R : Finset ℕ) (hR : ∀ r ∈ R, r < 60) (X z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) ≤
      (z : ℝ) +
      (R.card : ℝ) * (X : ℝ) / (60 * ∑ d ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ))) +
      (R.card : ℝ) * (((Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card : ℝ) ^ 2 := by
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)
  let L : ℝ := ∑ l ∈ D, (1 / (l.totient : ℝ))
  let mu : ℕ → ℝ := fun n => (-1 : ℝ) ^ n.primeFactors.card
  let lam : ℕ → ℝ := fun d =>
    (mu d * (d : ℝ)) / (L * (d.totient : ℝ)) *
      ∑ m ∈ D.filter (fun m => d * m ≤ z ∧ Nat.Coprime m d), (1 / (m.totient : ℝ))
  have h1D : 1 ∈ D := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_refl 1, hz⟩, squarefree_one, Nat.coprime_one_left 30⟩
  have hD_pos : ∀ d ∈ D, 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ Nat.Coprime d 30 := fun d hd => by
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩
  have hL_ge : 1 ≤ L := by
    have hterm : ∀ l ∈ D, (0 : ℝ) ≤ 1 / (l.totient : ℝ) := fun l _ => by positivity
    calc (1 : ℝ) = 1 / ((1 : ℕ).totient : ℝ) := by simp
      _ ≤ ∑ l ∈ D, (1 / (l.totient : ℝ)) := Finset.single_le_sum hterm h1D
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos hL_ge
  have hlam1 : lam 1 = 1 := by
    have hf : D.filter (fun m => 1 * m ≤ z ∧ Nat.Coprime m 1) = D := by
      ext m; simp only [Finset.mem_filter, one_mul, Nat.coprime_one_right_eq_true, and_true]
      constructor
      · intro hm; exact hm.1
      · intro hm; exact ⟨hm, (hD_pos m hm).2.1⟩
    simp only [lam, hf, Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one,
      mul_one, Nat.totient_one, mu]
    rw [one_div, inv_mul_cancel₀ hL_pos.ne']
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := fun d hd => by
    obtain ⟨hd1, hdz, hdSqf, hd30⟩ := hD_pos d hd
    have hd0 : d ≠ 0 := by omega
    let Mset := D.filter (fun m => d * m ≤ z ∧ Nat.Coprime m d)
    have hprod_le_L : (∑ t ∈ d.divisors, (1 / (t.totient : ℝ))) *
        (∑ m ∈ Mset, (1 / (m.totient : ℝ))) ≤ L := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let Pset := d.divisors ×ˢ Mset
      have hmap : Pset.image (fun x => x.1 * x.2) ⊆ D := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨⟨t, m⟩, htm, rfl⟩
        rw [Finset.mem_product, Nat.mem_divisors] at htm
        rcases htm with ⟨⟨htd, _⟩, hmM⟩
        rw [Finset.mem_filter] at hmM
        rcases hmM with ⟨hmD, hdmz, hcmd⟩
        obtain ⟨hm1, _, hmSqf, hm30⟩ := hD_pos m hmD
        have ht1 : 1 ≤ t := by
          by_contra h0; have : t = 0 := by omega
          rw [this, zero_dvd_iff] at htd; exact hd0 htd
        have htSqf : Squarefree t := hdSqf.squarefree_of_dvd htd
        have ht30 : Nat.Coprime t 30 := hd30.coprime_dvd_left htd
        have hctm : Nat.Coprime t m := hcmd.symm.coprime_dvd_left htd
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos ht1 hm1, ?_⟩, ?_, ht30.mul_left hm30⟩
        · exact (Nat.mul_le_mul_right m (Nat.le_of_dvd hd1 htd)).trans hdmz
        · exact (Nat.squarefree_mul hctm).mpr ⟨htSqf, hmSqf⟩
      have hinj : ∀ x ∈ Pset, ∀ y ∈ Pset, x.1 * x.2 = y.1 * y.2 → x = y := by
        rintro ⟨t1, m1⟩ hx ⟨t2, m2⟩ hy heq
        rw [Finset.mem_product, Nat.mem_divisors] at hx hy
        have h1d := hx.1.1
        have h2d := hy.1.1
        rw [Finset.mem_filter] at hx hy
        have hc1 : Nat.Coprime d m1 := hx.2.2.2.symm
        have hc2 : Nat.Coprime d m2 := hy.2.2.2.symm
        have hg1 : Nat.gcd d (t1 * m1) = t1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel_right t1 hc1.symm, Nat.gcd_eq_right h1d]
        have hg2 : Nat.gcd d (t2 * m2) = t2 := by
          rw [Nat.Coprime.gcd_mul_right_cancel_right t2 hc2.symm, Nat.gcd_eq_right h2d]
        have ht_eq : t1 = t2 := by rw [← hg1, heq, hg2]
        have ht1_pos : 0 < t1 := by
          by_contra h0; have : t1 = 0 := by omega
          rw [this, zero_dvd_iff] at h1d; exact hd0 h1d
        have hm_eq : m1 = m2 := by
          rw [ht_eq] at heq
          have : 0 < t2 := ht_eq ▸ ht1_pos
          exact mul_left_cancel₀ this.ne' heq
        exact Prod.ext ht_eq hm_eq
      have hterm_eq : ∀ x ∈ Pset, (1 / (x.1.totient : ℝ)) * (1 / (x.2.totient : ℝ)) =
          1 / ((x.1 * x.2).totient : ℝ) := fun ⟨t, m⟩ htm => by
        rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at htm
        have hcop : Nat.Coprime t m := htm.2.2.2.symm.coprime_dvd_left htm.1.1
        rw [Nat.totient_mul hcop]; push_cast; ring
      calc ∑ x ∈ Pset, (1 / (x.1.totient : ℝ)) * (1 / (x.2.totient : ℝ))
          = ∑ x ∈ Pset, (1 / ((x.1 * x.2).totient : ℝ)) := Finset.sum_congr rfl hterm_eq
        _ = ∑ u ∈ Pset.image (fun x => x.1 * x.2), (1 / (u.totient : ℝ)) :=
            (Finset.sum_image (f := fun u : ℕ => 1 / (u.totient : ℝ)) hinj).symm
        _ ≤ ∑ u ∈ D, (1 / (u.totient : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => by positivity
    rw [sum_inv_totient_divisors hdSqf hd0] at hprod_le_L
    have hmu_abs : |mu d| = 1 := by simp [mu]
    have hsum_nn : 0 ≤ ∑ m ∈ Mset, (1 / (m.totient : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
    have hlam_abs_eq : |lam d| = ((d : ℝ) / (L * (d.totient : ℝ))) *
        ∑ m ∈ Mset, (1 / (m.totient : ℝ)) := by
      simp only [lam, abs_mul, abs_div, hmu_abs, one_mul]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
      rw [abs_of_nonneg hd_nn, abs_of_nonneg hL_pos.le,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d.totient : ℝ)), abs_of_nonneg hsum_nn]
    rw [hlam_abs_eq]
    have h1 : ((d : ℝ) / (L * (d.totient : ℝ))) * ∑ m ∈ Mset, (1 / (m.totient : ℝ)) =
        (((d : ℝ) / (d.totient : ℝ)) * ∑ m ∈ Mset, (1 / (m.totient : ℝ))) / L := by ring
    rw [h1]
    exact (div_le_one hL_pos).mpr hprod_le_L
  have hdiag : ∀ l ∈ D, ∑ d ∈ D.filter (fun d => l ∣ d), lam d / (d : ℝ) =
      mu l / (L * (l.totient : ℝ)) := fun l hl => by
    obtain ⟨hl1, hlz, hlSqf, hl30⟩ := hD_pos l hl
    have hl0 : l ≠ 0 := by omega
    have hlt_pos : (0 : ℝ) < (l.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hl1)
    let P_pairs := (D ×ˢ D).filter (fun x => l * (x.1 * x.2) ≤ z ∧
      Nat.Coprime x.1 l ∧ Nat.Coprime x.2 (l * x.1))
    let S_inner := ∑ d ∈ D.filter (fun d => l ∣ d), lam d / (d : ℝ)
    have hstep1 : S_inner = (mu l / (L * (l.totient : ℝ))) *
        ∑ x ∈ P_pairs, mu x.1 / ((x.1.totient : ℝ) * (x.2.totient : ℝ)) := by
      have hbij : ∑ d ∈ D.filter (fun d => l ∣ d), lam d / (d : ℝ) =
          ∑ r ∈ D.filter (fun r => l * r ≤ z ∧ Nat.Coprime r l),
            (mu (l * r) / (L * ((l * r).totient : ℝ))) *
              ∑ m ∈ D.filter (fun m => l * r * m ≤ z ∧ Nat.Coprime m (l * r)),
                (1 / (m.totient : ℝ)) := by
        refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_filter] at hd
          rcases hd with ⟨hdD, hld⟩
          obtain ⟨hd1, hdz, hdSqf, hd30⟩ := hD_pos d hdD
          have hr1 : 1 ≤ d / l := Nat.div_pos (Nat.le_of_dvd hd1 hld) hl1
          have hrz : d / l ≤ z := (Nat.div_le_self d l).trans hdz
          have hrSqf : Squarefree (d / l) := hdSqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hld)
          have hr30 : Nat.Coprime (d / l) 30 := hd30.coprime_dvd_left (Nat.div_dvd_of_dvd hld)
          have hcl : Nat.Coprime (d / l) l := (sqf_coprime_div hdSqf hld).symm
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrz⟩, hrSqf, hr30⟩, ?_, hcl⟩
          rw [Nat.mul_div_cancel' hld]; exact hdz
        · intro d1 hd1 d2 hd2 heq
          rw [Finset.mem_filter] at hd1 hd2
          have := congrArg (fun x => l * x) heq
          simpa [Nat.mul_div_cancel' hd1.2, Nat.mul_div_cancel' hd2.2] using this
        · intro r hr
          rw [Finset.mem_filter] at hr
          rcases hr with ⟨hrD, hlr_z, hcl⟩
          obtain ⟨hr1, _, hrSqf, hr30⟩ := hD_pos r hrD
          refine ⟨l * r, ?_, Nat.mul_div_cancel_left r hl1⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hl1 hr1, hlr_z⟩,
            (Nat.squarefree_mul hcl.symm).mpr ⟨hlSqf, hrSqf⟩, hl30.mul_left hr30⟩, dvd_mul_right l r⟩
        · intro d hd
          rw [Finset.mem_filter] at hd
          obtain ⟨hd1, _, _, _⟩ := hD_pos d hd.1
          have hdl : l * (d / l) = d := Nat.mul_div_cancel' hd.2
          have hdt_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
          have hd_ne : (d : ℝ) ≠ 0 := by positivity
          dsimp only [lam]
          rw [hdl]
          field_simp [hd_ne, hL_pos.ne', hdt_pos.ne']
      change S_inner = _ at hbij
      rw [hbij]
      have hterm_r : ∀ r ∈ D.filter (fun r => l * r ≤ z ∧ Nat.Coprime r l),
          (mu (l * r) / (L * ((l * r).totient : ℝ))) *
            ∑ m ∈ D.filter (fun m => l * r * m ≤ z ∧ Nat.Coprime m (l * r)), (1 / (m.totient : ℝ)) =
          (mu l / (L * (l.totient : ℝ))) *
            ∑ m ∈ D.filter (fun m => l * r * m ≤ z ∧ Nat.Coprime m (l * r)),
              (mu r / ((r.totient : ℝ) * (m.totient : ℝ))) := by
        intro r hr
        rw [Finset.mem_filter] at hr
        rcases hr with ⟨hrD, _, hrl⟩
        obtain ⟨hr1, _, _, _⟩ := hD_pos r hrD
        have hmu_lr : mu (l * r) = mu l * mu r := by
          have hr0 : r ≠ 0 := by omega
          dsimp only [mu]
          rw [Nat.primeFactors_mul hl0 hr0,
            Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hrl.symm), pow_add]
        have htot_lr : (l * r).totient = l.totient * r.totient := Nat.totient_mul hrl.symm
        rw [hmu_lr, htot_lr]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_filter] at hm
        obtain ⟨hm1, _, _, _⟩ := hD_pos m hm.1
        push_cast
        have hrt_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
        have hmt_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm1)
        field_simp [hL_pos.ne', hlt_pos.ne', hrt_pos.ne', hmt_pos.ne']
      rw [Finset.sum_congr rfl hterm_r, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hx1D, _, hx1_cop⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hx2D, hx2_mul, hx2_cop⟩ := Finset.mem_filter.mp hx2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1D, hx2D⟩,
          by simpa [mul_assoc] using hx2_mul, hx1_cop, hx2_cop⟩
      · rintro ⟨r1, m1⟩ _ ⟨r2, m2⟩ _ heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rfl
      · rintro ⟨r, m⟩ hrm
        rw [Finset.mem_filter, Finset.mem_product] at hrm
        obtain ⟨hm1, _, _, _⟩ := hD_pos m hrm.1.2
        have hlr : l * r ≤ l * (r * m) := Nat.mul_le_mul_left l (Nat.le_mul_of_pos_right r hm1)
        refine ⟨Sigma.mk r m, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hrm.1.1, hlr.trans hrm.2.1, hrm.2.2.1⟩,
          Finset.mem_filter.mpr ⟨hrm.1.2, by simpa [mul_assoc] using hrm.2.1, hrm.2.2.2⟩⟩, rfl⟩
      · intro x _; rfl
    have hstep2 : ∑ x ∈ P_pairs, mu x.1 / ((x.1.totient : ℝ) * (x.2.totient : ℝ)) =
        ∑ u ∈ D.filter (fun u => l * u ≤ z ∧ Nat.Coprime u l),
          (1 / (u.totient : ℝ)) * ∑ r ∈ u.divisors, mu r := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => Sigma.mk (x.1 * x.2) x.1) ?_ ?_ ?_ ?_
      · rintro ⟨r, m⟩ hrm
        rw [Finset.mem_filter, Finset.mem_product] at hrm
        obtain ⟨hr1, _, hrSqf, hr30⟩ := hD_pos r hrm.1.1
        obtain ⟨hm1, _, hmSqf, hm30⟩ := hD_pos m hrm.1.2
        have hcml : Nat.Coprime m l := hrm.2.2.2.coprime_dvd_right (dvd_mul_right l r)
        have hcmr : Nat.Coprime m r := hrm.2.2.2.coprime_dvd_right (dvd_mul_left r l)
        have hrmD : r * m ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hm1,
            (Nat.le_mul_of_pos_left (r * m) hl1).trans hrm.2.1⟩,
           (Nat.squarefree_mul hcmr.symm).mpr ⟨hrSqf, hmSqf⟩, hr30.mul_left hm30⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hrmD, hrm.2.1, hrm.2.2.1.mul_left hcml⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right r m, (Nat.mul_pos hr1 hm1).ne'⟩⟩
      · rintro ⟨r1, m1⟩ h1 ⟨r2, m2⟩ h2 heq
        rw [Finset.mem_filter, Finset.mem_product] at h1 h2
        obtain ⟨hr1, _, _, _⟩ := hD_pos r1 h1.1.1
        have hr_eq : r1 = r2 := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
        have hmul_eq : r1 * m1 = r2 * m2 := congrArg Sigma.fst heq
        rw [hr_eq] at hmul_eq
        have hr2_pos : 0 < r2 := by omega
        exact Prod.ext hr_eq (mul_left_cancel₀ hr2_pos.ne' hmul_eq)
      · rintro ⟨u, r⟩ hur
        rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hur
        rcases hur with ⟨⟨huD, hluz, hcul⟩, hru, hu0⟩
        obtain ⟨hu1, huz, huSqf, hu30⟩ := hD_pos u huD
        have hr1 : 1 ≤ r := by
          by_contra h0; have : r = 0 := by omega
          rw [this, zero_dvd_iff] at hru; exact hu0 hru
        have hm1 : 1 ≤ u / r := Nat.div_pos (Nat.le_of_dvd hu1 hru) hr1
        have hrD : r ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hr1, (Nat.le_of_dvd hu1 hru).trans huz⟩,
           huSqf.squarefree_of_dvd hru, hu30.coprime_dvd_left hru⟩
        have hmD : u / r ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hm1, (Nat.div_le_self u r).trans huz⟩,
           huSqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hru),
           hu30.coprime_dvd_left (Nat.div_dvd_of_dvd hru)⟩
        have hcr_m : Nat.Coprime (u / r) r := (sqf_coprime_div huSqf hru).symm
        have hcr_l : Nat.Coprime r l := hcul.coprime_dvd_left hru
        have hcm_l : Nat.Coprime (u / r) l := hcul.coprime_dvd_left (Nat.div_dvd_of_dvd hru)
        refine ⟨(r, u / r), ?_, Sigma.ext (Nat.mul_div_cancel' hru) (by simp)⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hrD, hmD⟩, ?_, hcr_l, hcm_l.mul_right hcr_m⟩
        rwa [Nat.mul_div_cancel' hru]
      · rintro ⟨r, m⟩ hrm
        rw [Finset.mem_filter, Finset.mem_product] at hrm
        have hcmr : Nat.Coprime r m := (hrm.2.2.2.coprime_dvd_right (dvd_mul_left r l)).symm
        rw [Nat.totient_mul hcmr]; push_cast; ring
    have hstep3 : ∑ u ∈ D.filter (fun u => l * u ≤ z ∧ Nat.Coprime u l),
        (1 / (u.totient : ℝ)) * ∑ r ∈ u.divisors, mu r = 1 := by
      have hterm_u : ∀ u ∈ D.filter (fun u => l * u ≤ z ∧ Nat.Coprime u l),
          (1 / (u.totient : ℝ)) * ∑ r ∈ u.divisors, mu r = if u = 1 then (1 : ℝ) else 0 := by
        intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨hu1, _, huSqf, _⟩ := hD_pos u hu.1
        rw [sum_mu_divisors_sqf huSqf (by omega)]
        by_cases hu_eq : u = 1
        · subst hu_eq; simp
        · simp [hu_eq]
      rw [Finset.sum_congr rfl hterm_u, Finset.sum_ite_eq']
      have h1mem : 1 ∈ D.filter (fun u => l * u ≤ z ∧ Nat.Coprime u l) :=
        Finset.mem_filter.mpr ⟨h1D, by simpa using hlz, Nat.coprime_one_left l⟩
      simp [h1mem]
    change S_inner = mu l / (L * (l.totient : ℝ))
    rw [hstep1, hstep2, hstep3, mul_one]
  let P60 := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)
  let A60 := (Finset.Icc 1 X).filter (fun n => n % 60 ∈ R)
  have hP_split : P60.card ≤ z + (P60.filter (fun p => z < p)).card := by
    have hsub : P60 = P60.filter (fun p => p ≤ z) ∪ P60.filter (fun p => z < p) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hpz : p ≤ z
      · simp [hpz, show ¬ z < p by omega]
      · simp [hpz, show z < p by omega]
    have hle_z : (P60.filter (fun p => p ≤ z)).card ≤ z := by
      have hs : P60.filter (fun p => p ≤ z) ⊆ Finset.Icc 1 z := fun p hp => by
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.1.1, hp.2⟩
      exact (Finset.card_le_card hs).trans (by simp)
    have hcard_le := Finset.card_union_le (P60.filter (fun p => p ≤ z)) (P60.filter (fun p => z < p))
    rw [← hsub] at hcard_le
    omega
  have hP_le_R : ((P60.filter (fun p => z < p)).card : ℝ) ≤
      ∑ n ∈ A60, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 := by
    have hP_sub : P60.filter (fun p => z < p) ⊆ A60 := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨hp.1.1, hp.1.2.2⟩
    have hwt : ∀ n ∈ P60.filter (fun p => z < p),
        (1 : ℝ) ≤ (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      have hp_prime : p.Prime := hp.1.2.1
      have hzp : z < p := hp.2
      have hterm : ∀ d ∈ D, (if d ∣ p then lam d else 0) = (if d = 1 then (1 : ℝ) else 0) := by
        intro d hd
        obtain ⟨hd1, hdz, _, _⟩ := hD_pos d hd
        by_cases hdp : d ∣ p
        · have hd1_eq : d = 1 := by
            rcases (Nat.dvd_prime hp_prime).mp hdp with rfl | rfl
            · rfl
            · omega
          rw [hd1_eq]; simp [hlam1]
        · have hdne : d ≠ 1 := fun h => hdp (h ▸ one_dvd p)
          simp [hdp, hdne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [h1D]
    calc ((P60.filter (fun p => z < p)).card : ℝ)
        = ∑ _n ∈ P60.filter (fun p => z < p), (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ P60.filter (fun p => z < p), (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 :=
          Finset.sum_le_sum hwt
      _ ≤ ∑ n ∈ A60, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => sq_nonneg _
  have hQ_expand : ∑ n ∈ A60, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 =
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) := by
    have hsq : ∀ n : ℕ, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D, (if Nat.lcm d1 d2 ∣ n then lam d1 * lam d2 else 0) := fun n => by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
      by_cases h1 : d1 ∣ n <;> by_cases h2 : d2 ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
    rw [Finset.sum_congr rfl (fun n _ => hsq n), Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hQ_bound : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
      ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
      (R.card : ℝ) * (X : ℝ) / 60 * (∑ d1 ∈ D, ∑ d2 ∈ D, (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) +
      (R.card : ℝ) * (D.card : ℝ) ^ 2 := by
    have hpair : ∀ d1 ∈ D, ∀ d2 ∈ D,
        lam d1 * lam d2 * ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
        (R.card : ℝ) * (X : ℝ) / 60 * ((lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) + (R.card : ℝ) := by
      intro d1 hd1 d2 hd2
      obtain ⟨h11, _, _, h130⟩ := hD_pos d1 hd1
      obtain ⟨h21, _, _, h230⟩ := hD_pos d2 hd2
      have hm1 : 1 ≤ Nat.lcm d1 d2 := Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
      have hm30 : Nat.Coprime (Nat.lcm d1 d2) 30 := (h130.mul_left h230).coprime_dvd_left (Nat.lcm_dvd_mul d1 d2)
      have herr := block_count_mod60_err R hR X (Nat.lcm d1 d2) hm1 hm30
      have hA_eq : A60.filter (fun n => Nat.lcm d1 d2 ∣ n) =
          (Finset.Icc 1 X).filter (fun n => n % 60 ∈ R ∧ Nat.lcm d1 d2 ∣ n) := by
        ext n; simp only [A60, Finset.mem_filter]; tauto
      rw [hA_eq]
      have hlam_p : |lam d1 * lam d2| ≤ 1 := by
        rw [abs_mul]; nlinarith [hlam_abs d1 hd1, hlam_abs d2 hd2, abs_nonneg (lam d1), abs_nonneg (lam d2)]
      let err := (((Finset.Icc 1 X).filter (fun n => n % 60 ∈ R ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
        (R.card : ℝ) * (X : ℝ) / (60 * (Nat.lcm d1 d2 : ℝ))
      have herr_mul : lam d1 * lam d2 * err ≤ (R.card : ℝ) := by
        have h1 : lam d1 * lam d2 * err ≤ |lam d1 * lam d2| * |err| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : |lam d1 * lam d2| * |err| ≤ 1 * (R.card : ℝ) :=
          mul_le_mul hlam_p herr (abs_nonneg _) (by positivity)
        linarith
      have hsub_eq : lam d1 * lam d2 * (((Finset.Icc 1 X).filter (fun n =>
          n % 60 ∈ R ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
          (R.card : ℝ) * (X : ℝ) / 60 * ((lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) = lam d1 * lam d2 * err := by
        dsimp only [err]; ring
      linarith [hsub_eq, herr_mul]
    calc ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ)
        ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, ((R.card : ℝ) * (X : ℝ) / 60 * ((lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) + (R.card : ℝ)) :=
          Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hpair d1 hd1 d2 hd2
      _ = (R.card : ℝ) * (X : ℝ) / 60 * (∑ d1 ∈ D, ∑ d2 ∈ D, (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) +
            (R.card : ℝ) * (D.card : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hQ_eval : ∑ d1 ∈ D, ∑ d2 ∈ D, (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ) = 1 / L := by
    have hsplit_lcm : ∀ d1 ∈ D, ∀ d2 ∈ D,
        (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ) =
        ∑ l ∈ D, (if l ∣ d1 ∧ l ∣ d2 then
          (l.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0) := by
      intro d1 hd1 d2 hd2
      obtain ⟨h11, h1z, h1Sqf, h130⟩ := hD_pos d1 hd1
      obtain ⟨h21, _, _, _⟩ := hD_pos d2 hd2
      have hgcd_ne0 : Nat.gcd d1 d2 ≠ 0 := Nat.gcd_ne_zero_left (by omega)
      have hgcd_lcm : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d1 d2
      have hd1_ne0 : (d1 : ℝ) ≠ 0 := by positivity
      have hd2_ne0 : (d2 : ℝ) ≠ 0 := by positivity
      have hlcm_ne0 : (Nat.lcm d1 d2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
      have h1 : (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ) =
          (Nat.gcd d1 d2 : ℝ) * ((lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))) := by
        field_simp [hlcm_ne0, hd1_ne0, hd2_ne0]
        linear_combination (lam d1 * lam d2) * hgcd_lcm.symm
      rw [h1]
      have hdiv_eq : (Nat.gcd d1 d2).divisors = D.filter (fun l => l ∣ d1 ∧ l ∣ d2) := by
        ext l
        rw [Nat.mem_divisors, Nat.dvd_gcd_iff, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hl_d1, hl_d2⟩, _⟩
          have hl1 : 1 ≤ l := by
            by_contra h0; have : l = 0 := by omega
            rw [this, zero_dvd_iff] at hl_d1; omega
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, (Nat.le_of_dvd h11 hl_d1).trans h1z⟩,
            h1Sqf.squarefree_of_dvd hl_d1, h130.coprime_dvd_left hl_d1⟩, hl_d1, hl_d2⟩
        · rintro ⟨_, hl_d1, hl_d2⟩
          exact ⟨⟨hl_d1, hl_d2⟩, hgcd_ne0⟩
      have htot : (Nat.gcd d1 d2 : ℝ) = ∑ l ∈ D.filter (fun l => l ∣ d1 ∧ l ∣ d2), (l.totient : ℝ) := by
        rw [← hdiv_eq]; exact_mod_cast (Nat.sum_totient (Nat.gcd d1 d2)).symm
      rw [htot, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => hsplit_lcm d1 hd1 d2 hd2]
    have hswap1 : (∑ d1 ∈ D, ∑ d2 ∈ D, ∑ l ∈ D, (if l ∣ d1 ∧ l ∣ d2 then
        (l.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0)) =
        ∑ l ∈ D, (l.totient : ℝ) * (∑ d1 ∈ D.filter (fun d => l ∣ d), lam d1 / (d1 : ℝ)) *
          (∑ d2 ∈ D.filter (fun d => l ∣ d), lam d2 / (d2 : ℝ)) := by
      have h1 : ∀ d1 ∈ D, (∑ d2 ∈ D, ∑ l ∈ D, (if l ∣ d1 ∧ l ∣ d2 then
          (l.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0)) =
          ∑ l ∈ D, (if l ∣ d1 then (l.totient : ℝ) * (lam d1 / (d1 : ℝ)) *
            ∑ d2 ∈ D.filter (fun d => l ∣ d), lam d2 / (d2 : ℝ) else 0) := by
        intro d1 _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hld1 : l ∣ d1
        · simp only [hld1, true_and, ↓reduceIte, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          split_ifs <;> ring
        · simp only [hld1, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap1]
    have hterm_l : ∀ l ∈ D,
        (l.totient : ℝ) * (∑ d1 ∈ D.filter (fun d => l ∣ d), lam d1 / (d1 : ℝ)) *
          (∑ d2 ∈ D.filter (fun d => l ∣ d), lam d2 / (d2 : ℝ)) =
        (1 / L ^ 2) * (1 / (l.totient : ℝ)) := fun l hl => by
      obtain ⟨hl1, _, _, _⟩ := hD_pos l hl
      have hlt_pos : (0 : ℝ) < (l.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hl1)
      rw [hdiag l hl]
      have hmu2 : mu l * mu l = 1 := by simp [mu, ← pow_add, ← two_mul]
      calc (l.totient : ℝ) * (mu l / (L * (l.totient : ℝ))) * (mu l / (L * (l.totient : ℝ)))
          = (mu l * mu l) * ((l.totient : ℝ) / ((L * (l.totient : ℝ)) * (L * (l.totient : ℝ)))) := by ring
        _ = 1 * ((l.totient : ℝ) / ((L * (l.totient : ℝ)) * (L * (l.totient : ℝ)))) := by rw [hmu2]
        _ = (1 / L ^ 2) * (1 / (l.totient : ℝ)) := by field_simp [hL_pos.ne', hlt_pos.ne']
    rw [Finset.sum_congr rfl hterm_l, ← Finset.mul_sum]
    change (1 / L ^ 2) * L = 1 / L
    field_simp [hL_pos.ne']
  have hP_cardR : (P60.card : ℝ) ≤ (z : ℝ) + ((P60.filter (fun p => z < p)).card : ℝ) := by
    exact_mod_cast hP_split
  have hR_bound : ((P60.filter (fun p => z < p)).card : ℝ) ≤
      (R.card : ℝ) * (X : ℝ) / 60 * (1 / L) + (R.card : ℝ) * (D.card : ℝ) ^ 2 := by
    calc ((P60.filter (fun p => z < p)).card : ℝ)
        ≤ ∑ n ∈ A60, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 := hP_le_R
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
            ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) := hQ_expand
      _ ≤ (R.card : ℝ) * (X : ℝ) / 60 * (∑ d1 ∈ D, ∑ d2 ∈ D, (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) +
            (R.card : ℝ) * (D.card : ℝ) ^ 2 := hQ_bound
      _ = (R.card : ℝ) * (X : ℝ) / 60 * (1 / L) + (R.card : ℝ) * (D.card : ℝ) ^ 2 := by rw [hQ_eval]
  calc (P60.card : ℝ) ≤ (z : ℝ) + ((P60.filter (fun p => z < p)).card : ℝ) := hP_cardR
    _ ≤ (z : ℝ) + ((R.card : ℝ) * (X : ℝ) / 60 * (1 / L) + (R.card : ℝ) * (D.card : ℝ) ^ 2) := by
        linarith [hR_bound]
    _ = (z : ℝ) + (R.card : ℝ) * (X : ℝ) / (60 * L) + (R.card : ℝ) * (D.card : ℝ) ^ 2 := by ring

private lemma d_eq_fast {z : ℕ} (hz : z ≤ 300) :
    (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30) =
    (Finset.Icc 1 z).filter (fun d => Nat.Coprime d 30 ∧ d % 49 ≠ 0 ∧ d % 121 ≠ 0 ∧
      d % 169 ≠ 0 ∧ d % 289 ≠ 0) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hdSqf, hd30⟩
    refine ⟨h1, hd30, ?_, ?_, ?_, ?_⟩
    · intro h49; exact (by decide : ¬ IsUnit 7) (hdSqf 7 (by omega))
    · intro h121; exact (by decide : ¬ IsUnit 11) (hdSqf 11 (by omega))
    · intro h169; exact (by decide : ¬ IsUnit 13) (hdSqf 13 (by omega))
    · intro h289; exact (by decide : ¬ IsUnit 17) (hdSqf 17 (by omega))
  · rintro ⟨h1, hd30, h49, h121, h169, h289⟩
    refine ⟨h1, ?_, hd30⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp ⟨k, hpk⟩
    have hp17 : p ≤ 17 := by
      by_contra hp18
      have : 18 ≤ p := by omega
      have h18 : 324 ≤ p * p := by nlinarith
      have hpos_k : 1 ≤ k := by
        by_contra hk; have : k = 0 := by omega
        rw [this, mul_zero] at hpk; omega
      have : 324 ≤ d := by nlinarith
      omega
    have hndvd : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro hpeq <;> subst hpeq
      · have : 2 ∣ Nat.gcd d 30 := Nat.dvd_gcd ⟨2 * k, by linarith⟩ (by decide)
        rw [hd30] at this; exact absurd this (by decide)
      · have : 3 ∣ Nat.gcd d 30 := Nat.dvd_gcd ⟨3 * k, by linarith⟩ (by decide)
        rw [hd30] at this; exact absurd this (by decide)
      · have : 5 ∣ Nat.gcd d 30 := Nat.dvd_gcd ⟨5 * k, by linarith⟩ (by decide)
        rw [hd30] at this; exact absurd this (by decide)
    have hcases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
      have hpr := hp
      have hplt : p < 18 := by omega
      interval_cases p <;> first | exact absurd hpr (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega

private lemma sum_inv_totient_ge_of_nat (D : Finset ℕ) (S : ℕ)
    (hS : S ≤ ∑ d ∈ D, 1000000 / d.totient) :
    (S : ℝ) / 1000000 ≤ ∑ d ∈ D, (1 / (d.totient : ℝ)) := by
  have h1 : (S : ℝ) ≤ ∑ d ∈ D, (1000000 / d.totient : ℕ) := by exact_mod_cast hS
  have h2 : ∀ d ∈ D, ((1000000 / d.totient : ℕ) : ℝ) ≤ 1000000 * (1 / (d.totient : ℝ)) := fun d _ => by
    by_cases hdt : d.totient = 0
    · simp [hdt]
    · have hpos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdt)
      rw [mul_one_div, le_div_iff₀ hpos]
      exact_mod_cast Nat.div_mul_le_self 1000000 d.totient
  have h3 : (S : ℝ) ≤ 1000000 * ∑ d ∈ D, (1 / (d.totient : ℝ)) := by
    rw [Finset.mul_sum]
    push_cast at h1
    exact h1.trans (Finset.sum_le_sum h2)
  linarith

private lemma d29_bound :
    ((Finset.Icc 1 29).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card = 8 ∧
    (1549222 : ℝ) / 1000000 ≤
      ∑ d ∈ (Finset.Icc 1 29).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ)) := by
  rw [d_eq_fast (by decide)]
  let D := (Finset.Icc 1 29).filter (fun d => Nat.Coprime d 30 ∧ d % 49 ≠ 0 ∧ d % 121 ≠ 0 ∧
    d % 169 ≠ 0 ∧ d % 289 ≠ 0)
  have hdec : D.card = 8 ∧ ∑ d ∈ D, 1000000 / d.totient = 1549222 := by decide +kernel
  exact ⟨hdec.1, sum_inv_totient_ge_of_nat D 1549222 (le_of_eq hdec.2.symm)⟩

private lemma d100_bound :
    ((Finset.Icc 1 100).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card = 25 ∧
    (1854689 : ℝ) / 1000000 ≤
      ∑ d ∈ (Finset.Icc 1 100).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ)) := by
  rw [d_eq_fast (by decide)]
  let D := (Finset.Icc 1 100).filter (fun d => Nat.Coprime d 30 ∧ d % 49 ≠ 0 ∧ d % 121 ≠ 0 ∧
    d % 169 ≠ 0 ∧ d % 289 ≠ 0)
  have hdec : D.card = 25 ∧ ∑ d ∈ D, 1000000 / d.totient = 1854689 := by decide +kernel
  exact ⟨hdec.1, sum_inv_totient_ge_of_nat D 1854689 (le_of_eq hdec.2.symm)⟩

private lemma d300_bound :
    ((Finset.Icc 1 300).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card = 76 ∧
    (2151904 : ℝ) / 1000000 ≤
      ∑ d ∈ (Finset.Icc 1 300).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ)) := by
  rw [d_eq_fast (by decide)]
  let D := (Finset.Icc 1 300).filter (fun d => Nat.Coprime d 30 ∧ d % 49 ≠ 0 ∧ d % 121 ≠ 0 ∧
    d % 169 ≠ 0 ∧ d % 289 ≠ 0)
  have hdec : D.card = 76 ∧ ∑ d ∈ D, 1000000 / d.totient = 2151904 := by decide +kernel
  exact ⟨hdec.1, sum_inv_totient_ge_of_nat D 2151904 (le_of_eq hdec.2.symm)⟩

private lemma log_lt_of_pow_lt {a : ℝ} {p q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (h : a ^ q < (2.718 : ℝ) ^ p) :
    Real.log a < (p : ℝ) / (q : ℝ) := by
  have he : (2.718 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp : Real.exp 1 ^ p = Real.exp (p : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hlt : a ^ q < Real.exp (p : ℝ) := by
    by_cases hp : p = 0
    · subst hp; simp at h ⊢; exact h
    · exact h.trans ((pow_lt_pow_left₀ he (by norm_num) hp).trans_eq hexp)
  have hlog := Real.log_lt_log (pow_pos ha q) hlt
  rw [Real.log_pow, Real.log_exp] at hlog
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hq)).mpr (by linarith)

private lemma log_ten_gt : (23 / 10 : ℝ) < Real.log 10 := by
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpow : (2.7182818286 : ℝ) ^ 23 < (10 : ℝ) ^ 10 := by norm_num
  have hexp23 : Real.exp 1 ^ 23 = Real.exp ((23 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hlt : Real.exp (23 : ℝ) < (10 : ℝ) ^ 10 := by
    calc Real.exp (23 : ℝ) = Real.exp ((23 : ℕ) : ℝ) := by norm_num
      _ = Real.exp 1 ^ 23 := hexp23.symm
      _ < (2.7182818286 : ℝ) ^ 23 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
      _ < (10 : ℝ) ^ 10 := hpow
  have hlog := Real.log_lt_log (Real.exp_pos 23) hlt
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma sqf_prod_of_primes (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) :
    Squarefree (∏ p ∈ F, p) ∧ (∏ p ∈ F, p).primeFactors = F ∧
      (∏ p ∈ F, p).totient = ∏ p ∈ F, (p - 1) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hF p (Finset.mem_insert_self p s)
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun q hq => hF q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hqs => ?_
      have hq := hF q (Finset.mem_insert_of_mem hqs)
      exact (hp.coprime_iff_not_dvd).mpr fun hdiv => by
        have := (Nat.Prime.dvd_iff_eq hq hp.ne_one).mp hdiv
        subst this; exact hps hqs
    have hs0 : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hqs =>
      (hF q (Finset.mem_insert_of_mem hqs)).ne_zero
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih1⟩
    · rw [Nat.primeFactors_mul hp.ne_zero hs0, hp.primeFactors, ih2, Finset.singleton_union]
    · rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih3]

private lemma sum_inv_primes_subset_le (z : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ M : Finset ℕ, (∀ m ∈ M, 1 ≤ m ∧ m ≤ z ∧ m.primeFactors ⊆ S) →
      ∑ m ∈ M, (1 / (m : ℝ)) ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro M hM
    have hsub : M ⊆ {1} := fun m hm => by
      obtain ⟨hm1, _, hmp⟩ := hM m hm
      rw [Finset.subset_empty] at hmp
      have hm_eq : m = 1 := by
        by_contra hm_ne1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hm_ne1
        have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
        rw [hmp] at hmem; simp at hmem
      simp [hm_eq]
    calc ∑ m ∈ M, (1 / (m : ℝ)) ≤ ∑ m ∈ ({1} : Finset ℕ), (1 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ ∅, ((p : ℝ) / ((p : ℝ) - 1)) := by simp
  | @insert p s hps ih =>
    intro M hM
    have hp := hS p (Finset.mem_insert_self p s)
    have hss : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hmaps : ∀ m ∈ M, padicValNat p m ∈ Finset.range (z + 1) := fun m hm => by
      obtain ⟨hm1, hmz, _⟩ := hM m hm
      rw [Finset.mem_range]
      have hpow : p ^ padicValNat p m ∣ m := pow_padicValNat_dvd
      have hle_m : p ^ padicValNat p m ≤ m := Nat.le_of_dvd hm1 hpow
      have hk_lt : padicValNat p m < p ^ padicValNat p m := by
        calc padicValNat p m < 2 ^ padicValNat p m := Nat.lt_two_pow_self
          _ ≤ p ^ padicValNat p m := Nat.pow_le_pow_left hp.two_le _
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ k ∈ Finset.range (z + 1),
        ∑ m ∈ M.filter (fun m => padicValNat p m = k), (1 / (m : ℝ)) ≤
          (1 / (p : ℝ)) ^ k * ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) := by
      intro k _
      let Mk := M.filter (fun m => padicValNat p m = k)
      let Mk' := Mk.image (fun m => m / p ^ k)
      have hM'_prop : ∀ m' ∈ Mk', 1 ≤ m' ∧ m' ≤ z ∧ m'.primeFactors ⊆ s := by
        intro m' hm'
        rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
        rw [Finset.mem_filter] at hm
        obtain ⟨hm1, hmz, hmp⟩ := hM m hm.1
        have hpk : p ^ k ∣ m := hm.2 ▸ pow_padicValNat_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        refine ⟨Nat.div_pos (Nat.le_of_dvd hm1 hpk) hpk_pos, (Nat.div_le_self m _).trans hmz, ?_⟩
        intro q hq
        have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hq,
           (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hpk), by omega⟩
        rcases Finset.mem_insert.mp (hmp hqm) with rfl | hqs
        · exfalso
          have hp_m' : q ∣ m / q ^ k := Nat.dvd_of_mem_primeFactors hq
          have hpk1 : q ^ (k + 1) ∣ m := by
            have := mul_dvd_mul_left (q ^ k) hp_m'
            rwa [Nat.mul_div_cancel' hpk, ← pow_succ] at this
          have hle_k1 : k + 1 ≤ padicValNat q m := by
            have : Fact q.Prime := ⟨hp⟩
            exact (padicValNat_dvd_iff_le (by omega)).mp hpk1
          omega
        · exact hqs
      have hinj : ∀ m1 ∈ Mk, ∀ m2 ∈ Mk, m1 / p ^ k = m2 / p ^ k → m1 = m2 := by
        intro m1 hm1 m2 hm2 heq
        rw [Finset.mem_filter] at hm1 hm2
        have h1 : p ^ k ∣ m1 := hm1.2 ▸ pow_padicValNat_dvd
        have h2 : p ^ k ∣ m2 := hm2.2 ▸ pow_padicValNat_dvd
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hterm : ∀ m ∈ Mk, (1 / (m : ℝ)) = (1 / (p : ℝ)) ^ k * (1 / ((m / p ^ k : ℕ) : ℝ)) := by
        intro m hm
        rw [Finset.mem_filter] at hm
        have h1 : p ^ k ∣ m := hm.2 ▸ pow_padicValNat_dvd
        have hmul : (m : ℝ) = (p : ℝ) ^ k * ((m / p ^ k : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' h1).symm
        rw [hmul]; simp [mul_comm]
      calc ∑ m ∈ Mk, (1 / (m : ℝ))
          = (1 / (p : ℝ)) ^ k * ∑ m ∈ Mk, (1 / ((m / p ^ k : ℕ) : ℝ)) := by
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        _ = (1 / (p : ℝ)) ^ k * ∑ m' ∈ Mk', (1 / (m' : ℝ)) := by
              rw [Finset.sum_image hinj]
        _ ≤ (1 / (p : ℝ)) ^ k * ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left (ih hss Mk' hM'_prop) (by positivity)
    have hgeom : ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ k ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hr_lt : (1 / (p : ℝ)) < 1 := div_lt_one (by positivity) |>.mpr hp1
      have h1r : 0 < 1 - (1 / (p : ℝ)) := sub_pos.mpr hr_lt
      rw [geom_sum_eq hr_lt.ne]
      have hnum : (1 / (p : ℝ)) ^ (z + 1) - 1 ≥ -1 := by
        have : 0 ≤ (1 / (p : ℝ)) ^ (z + 1) := by positivity
        linarith
      have hsub : 1 - (1 / (p : ℝ)) ^ (z + 1) ≤ 1 := by linarith
      calc ((1 / (p : ℝ)) ^ (z + 1) - 1) / (1 / (p : ℝ) - 1)
          = (1 - (1 / (p : ℝ)) ^ (z + 1)) / (1 - 1 / (p : ℝ)) := by
              rw [← neg_sub (1 : ℝ) ((1 / (p : ℝ)) ^ (z + 1)), ← neg_sub (1 : ℝ) (1 / (p : ℝ)), neg_div_neg_eq]
        _ ≤ 1 / (1 - 1 / (p : ℝ)) := div_le_div_of_nonneg_right hsub h1r.le
        _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp [show (p : ℝ) ≠ 0 by positivity]
    calc ∑ k ∈ Finset.range (z + 1), ∑ m ∈ M.filter (fun m => padicValNat p m = k), (1 / (m : ℝ))
        ≤ ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ k * ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) :=
          Finset.sum_le_sum hfiber
      _ = (∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ k) * ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) := by
          refine mul_le_mul_of_nonneg_right hgeom ?_
          refine Finset.prod_nonneg fun q hq => ?_
          have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (hss q hq).one_lt
          have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          positivity
      _ = ∏ q ∈ insert p s, ((q : ℝ) / ((q : ℝ) - 1)) :=
          (Finset.prod_insert (f := fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1)) hps).symm

private lemma analytic_L_lower {z : ℕ} (hz : 10 ≤ z) :
    Real.log ((z : ℝ) + 1) + 1 / 2 ≤
      (15 / 4 : ℝ) * ∑ d ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ)) := by
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)
  let skel : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (fun p => Nat.Coprime p 30), p
  have hmaps : ∀ n ∈ Finset.Icc 1 z, skel n ∈ D := fun n hn => by
    rw [Finset.mem_Icc] at hn
    let Fn := n.primeFactors.filter (fun p => Nat.Coprime p 30)
    have hFn : ∀ p ∈ Fn, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    obtain ⟨hsqf, _, _⟩ := sqf_prod_of_primes Fn hFn
    have hcop : Nat.Coprime (skel n) 30 := Nat.Coprime.prod_left fun p hp =>
      (Finset.mem_filter.mp hp).2
    have hdvd : skel n ∣ n := by
      have hn0 : n ≠ 0 := by omega
      have : ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p ∣ n) → (∏ p ∈ F, p) ∣ n := fun F hF => by
        induction F using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          rw [Finset.prod_insert hps]
          have hps' := ih fun q hq => hF q (Finset.mem_insert_of_mem hq)
          have hpp := hF p (Finset.mem_insert_self p s)
          have hc : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq => by
            have hqp := hF q (Finset.mem_insert_of_mem hq)
            exact (hpp.1.coprime_iff_not_dvd).mpr fun hd => by
              have := (Nat.Prime.dvd_iff_eq hqp.1 hpp.1.ne_one).mp hd
              subst this; exact hps hq
          exact hc.mul_dvd_of_dvd_of_dvd hpp.2 hps'
      exact this Fn fun p hp => by
        rw [Finset.mem_filter] at hp
        exact ⟨Nat.prime_of_mem_primeFactors hp.1, Nat.dvd_of_mem_primeFactors hp.1⟩
    have hs1 : 1 ≤ skel n := Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero (by omega) hdvd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, (Nat.le_of_dvd hn.1 hdvd).trans hn.2⟩,
      hsqf, hcop⟩
  have hharmonic : ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) ≤ (15 / 4 : ℝ) * ∑ d ∈ D, (1 / (d.totient : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    have hfiber : ∀ s ∈ D, ∑ n ∈ (Finset.Icc 1 z).filter (fun n => skel n = s), (1 / (n : ℝ)) ≤
        (15 / 4 : ℝ) * (1 / (s.totient : ℝ)) := fun s hs => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      obtain ⟨⟨hs1, _⟩, hsSqf, hs30⟩ := hs
      let Ns := (Finset.Icc 1 z).filter (fun n => skel n = s)
      let Ms := Ns.image (fun n => n / s)
      have hsdvd : ∀ n ∈ Ns, s ∣ n := fun n hn => by
        rw [Finset.mem_filter] at hn
        rw [← hn.2]
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn.1).1; omega
        have : ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p ∣ n) → (∏ p ∈ F, p) ∣ n := fun F hF => by
          induction F using Finset.induction_on with
          | empty => simp
          | @insert p t hpt ih =>
            rw [Finset.prod_insert hpt]
            have hpt' := ih fun q hq => hF q (Finset.mem_insert_of_mem hq)
            have hpp := hF p (Finset.mem_insert_self p t)
            have hc : Nat.Coprime p (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq => by
              have hqp := hF q (Finset.mem_insert_of_mem hq)
              exact (hpp.1.coprime_iff_not_dvd).mpr fun hd => by
                have := (Nat.Prime.dvd_iff_eq hqp.1 hpp.1.ne_one).mp hd
                subst this; exact hpt hq
            exact hc.mul_dvd_of_dvd_of_dvd hpp.2 hpt'
        exact this _ fun p hp => by
          rw [Finset.mem_filter] at hp
          exact ⟨Nat.prime_of_mem_primeFactors hp.1, Nat.dvd_of_mem_primeFactors hp.1⟩
      have hinj : ∀ n1 ∈ Ns, ∀ n2 ∈ Ns, n1 / s = n2 / s → n1 = n2 := fun n1 h1 n2 h2 heq => by
        rw [← Nat.mul_div_cancel' (hsdvd n1 h1), ← Nat.mul_div_cancel' (hsdvd n2 h2), heq]
      have hterm : ∀ n ∈ Ns, (1 / (n : ℝ)) = (1 / (s : ℝ)) * (1 / ((n / s : ℕ) : ℝ)) := fun n hn => by
        have hm : (n : ℝ) = (s : ℝ) * ((n / s : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (hsdvd n hn)).symm
        rw [hm]; simp [mul_comm]
      have hS_primes : ∀ p ∈ ({2, 3, 5} : Finset ℕ) ∪ s.primeFactors, p.Prime := fun p hp => by
        rw [Finset.mem_union] at hp
        rcases hp with h | h
        · simp at h; rcases h with rfl | rfl | rfl <;> decide
        · exact Nat.prime_of_mem_primeFactors h
      have hMs_prop : ∀ m ∈ Ms, 1 ≤ m ∧ m ≤ z ∧ m.primeFactors ⊆ {2, 3, 5} ∪ s.primeFactors := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hsn := hsdvd n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        refine ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hsn) hs1, (Nat.div_le_self n s).trans hn.1.2, ?_⟩
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqn : q ∣ n := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hsn)
        rw [Finset.mem_union]
        by_cases hq235 : q = 2 ∨ q = 3 ∨ q = 5
        · left; simp; tauto
        · right
          have hq30 : Nat.Coprime q 30 := by
            refine (hqp.coprime_iff_not_dvd).mpr fun hd30 => ?_
            have hle30 : q ≤ 30 := Nat.le_of_dvd (by decide) hd30
            have hlt31 : q < 31 := by omega
            interval_cases q <;> first | exact absurd hqp (by decide) | omega
          have hq_mem : q ∈ n.primeFactors.filter (fun p => Nat.Coprime p 30) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqn, by omega⟩, hq30⟩
          have hqs : q ∣ s := by
            rw [← hn.2]
            exact Finset.dvd_prod_of_mem id hq_mem
          exact Nat.mem_primeFactors.mpr ⟨hqp, hqs, by omega⟩
      have hsum_Ms := sum_inv_primes_subset_le z ({2, 3, 5} ∪ s.primeFactors) hS_primes Ms hMs_prop
      have hdisj235 : Disjoint ({2, 3, 5} : Finset ℕ) s.primeFactors :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
          have hps := Nat.dvd_of_mem_primeFactors h2
          simp at h1
          rcases h1 with rfl | rfl | rfl
          · exact absurd (Nat.dvd_gcd hps (by decide : 2 ∣ 30)) (by rw [hs30]; decide)
          · exact absurd (Nat.dvd_gcd hps (by decide : 3 ∣ 30)) (by rw [hs30]; decide)
          · exact absurd (Nat.dvd_gcd hps (by decide : 5 ∣ 30)) (by rw [hs30]; decide)
      have hprod_split : ∏ p ∈ ({2, 3, 5} : Finset ℕ) ∪ s.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
          (15 / 4 : ℝ) * ((s : ℝ) / (s.totient : ℝ)) := by
        rw [Finset.prod_union hdisj235]
        have h15_4 : ∏ p ∈ ({2, 3, 5} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = (15 / 4 : ℝ) := by
          norm_num
        have hsp : ∏ p ∈ s.primeFactors, p = s := prod_pf_of_sqf hsSqf (by omega)
        have hspf := fun p (hp : p ∈ s.primeFactors) => Nat.prime_of_mem_primeFactors hp
        obtain ⟨_, _, htot_s⟩ := sqf_prod_of_primes s.primeFactors hspf
        rw [hsp] at htot_s
        have htot_eq : ∏ p ∈ s.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) = (s : ℝ) / (s.totient : ℝ) := by
          have h1 : ∏ p ∈ s.primeFactors, (p : ℝ) = (s : ℝ) := by
            calc ∏ p ∈ s.primeFactors, (p : ℝ)
                = ((∏ p ∈ s.primeFactors, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
              _ = (s : ℝ) := by exact_mod_cast hsp
          have h2 : ∏ p ∈ s.primeFactors, ((p : ℝ) - 1) = (s.totient : ℝ) := by
            have : ∀ p ∈ s.primeFactors, (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := fun p hp => by
              have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
              rw [Nat.cast_sub hp1, Nat.cast_one]
            calc ∏ p ∈ s.primeFactors, ((p : ℝ) - 1)
                = ∏ p ∈ s.primeFactors, ((p - 1 : ℕ) : ℝ) := Finset.prod_congr rfl this
              _ = ((∏ p ∈ s.primeFactors, (p - 1) : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
              _ = (s.totient : ℝ) := by rw [← htot_s]
          rw [Finset.prod_div_distrib, h1, h2]
        rw [h15_4, htot_eq]
      calc ∑ n ∈ Ns, (1 / (n : ℝ))
          = (1 / (s : ℝ)) * ∑ n ∈ Ns, (1 / ((n / s : ℕ) : ℝ)) := by
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        _ = (1 / (s : ℝ)) * ∑ m ∈ Ms, (1 / (m : ℝ)) := by rw [Finset.sum_image hinj]
        _ ≤ (1 / (s : ℝ)) * ((15 / 4 : ℝ) * ((s : ℝ) / (s.totient : ℝ))) := by
              rw [← hprod_split]
              exact mul_le_mul_of_nonneg_left hsum_Ms (by positivity)
        _ = (15 / 4 : ℝ) * (1 / (s.totient : ℝ)) := by
              have hs_ne : (s : ℝ) ≠ 0 := by positivity
              field_simp [hs_ne]
    exact Finset.sum_le_sum hfiber
  have hlog_sub : ∀ n : ℕ, 1 ≤ n → Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h1
    have : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    linarith
  have hIoc_tele : ∀ b : ℕ, 10 ≤ b →
      Real.log ((b : ℝ) + 1) - Real.log 11 ≤ ∑ n ∈ Finset.Ioc 10 b, (1 / (n : ℝ)) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => simp; norm_num
    | succ b hb ih =>
      have hsplit : Finset.Ioc 10 (b + 1) = insert (b + 1) (Finset.Ioc 10 b) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      have hnot : b + 1 ∉ Finset.Ioc 10 b := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep := hlog_sub (b + 1) (by omega)
      push_cast at hstep ⊢
      linarith
  have hsplit_Icc : Finset.Icc 1 z = Finset.Icc 1 10 ∪ Finset.Ioc 10 z := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 10) (Finset.Ioc 10 z) := Finset.disjoint_left.mpr fun n h1 h2 => by
    simp at h1 h2; omega
  have h10 : ∑ n ∈ (Finset.Icc 1 10 : Finset ℕ), (1 / (n : ℝ)) = (7381 : ℝ) / 2520 := by
    have hq : ∑ n ∈ (Finset.Icc 1 10 : Finset ℕ), (1 / (n : ℚ)) = 7381 / 2520 := by
      norm_num [Finset.sum_Icc_succ_top]
    have hr := congrArg (Rat.cast (K := ℝ)) hq
    simpa [Rat.cast_sum] using hr
  have hlog11 : Real.log (11 : ℝ) < (12 : ℝ) / 5 :=
    log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
  have hlog_lower : Real.log ((z : ℝ) + 1) + 1 / 2 ≤ ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) := by
    rw [hsplit_Icc, Finset.sum_union hdisj, h10]
    linarith [hIoc_tele z hz]
  exact hlog_lower.trans hharmonic

private lemma card_D_le (z : ℕ) :
    ((Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card ≤ 8 * (z / 30 + 1) := by
  let R8 : Finset ℕ := (Finset.range 30).filter (fun r => Nat.Coprime r 30)
  have hR8 : R8.card = 8 := by decide
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)
  have himg : D.image (fun d => (d / 30, d % 30)) ⊆ Finset.range (z / 30 + 1) ×ˢ R8 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_product, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hd.1.2),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt d (by decide)), ?_⟩⟩
    change Nat.gcd (d % 30) 30 = 1
    rw [← Nat.gcd_rec 30 d, Nat.gcd_comm]
    exact hd.2.2
  have hinj : ∀ d1 ∈ D, ∀ d2 ∈ D, (d1 / 30, d1 % 30) = (d2 / 30, d2 % 30) → d1 = d2 := by
    intro d1 _ d2 _ heq
    have hq : d1 / 30 = d2 / 30 := (Prod.ext_iff.mp heq).1
    have hr : d1 % 30 = d2 % 30 := (Prod.ext_iff.mp heq).2
    omega
  calc D.card = (D.image (fun d => (d / 30, d % 30))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (z / 30 + 1) ×ˢ R8).card := Finset.card_le_card himg
    _ = (z / 30 + 1) * 8 := by rw [Finset.card_product, Finset.card_range, hR8]
    _ = 8 * (z / 30 + 1) := mul_comm _ _

private lemma log_div_sqrt_le {X X0 : ℝ} (hX0 : 10 ≤ X0) (hX : X0 ≤ X)
    {x0_hi : ℝ} (hx0 : Real.log X0 ≤ x0_hi) :
    Real.log X / Real.sqrt X ≤ x0_hi / Real.sqrt X0 := by
  have hX0pos : 0 < X0 := by linarith
  have hXpos : 0 < X := by linarith
  let u := Real.sqrt (X / X0)
  have hu1 : 1 ≤ u := by
    rw [Real.le_sqrt' (by positivity), one_pow, one_le_div hX0pos]; exact hX
  have hu_pos : 0 < u := by linarith
  have hlog_u : Real.log (X / X0) ≤ 2 * (u - 1) := by
    have hsq : X / X0 = u * u := (Real.mul_self_sqrt (div_pos hXpos hX0pos).le).symm
    rw [hsq, Real.log_mul hu_pos.ne' hu_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have h2_le : 2 ≤ Real.log X0 := by
    have hpow : (2.7182818286 : ℝ) ^ 2 < 10 := by norm_num
    have hexp2 : Real.exp (2 : ℝ) < 10 := by
      have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      have h1 : Real.exp 1 ^ 2 = Real.exp (2 : ℕ) := by rw [← Real.exp_nat_mul, mul_one]
      have h2 := (pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)).trans hpow
      simpa [h1] using h2
    have hl10 : (2 : ℝ) < Real.log 10 := by
      have := Real.log_lt_log (Real.exp_pos 2) hexp2
      rwa [Real.log_exp] at this
    exact hl10.le.trans (Real.log_le_log (by norm_num) hX0)
  have hlogX : Real.log X ≤ Real.log X0 * u := by
    have hdiv : X = X0 * (X / X0) := (mul_div_cancel₀ X hX0pos.ne').symm
    have hmul : Real.log X = Real.log X0 + Real.log (X / X0) := by
      conv_lhs => rw [hdiv]
      exact Real.log_mul hX0pos.ne' (div_pos hXpos hX0pos).ne'
    have h2u : 2 * (u - 1) ≤ Real.log X0 * (u - 1) :=
      mul_le_mul_of_nonneg_right h2_le (by linarith)
    linarith
  have hsqrtX : Real.sqrt X = Real.sqrt X0 * u := by
    rw [← Real.sqrt_mul hX0pos.le, mul_div_cancel₀ X hX0pos.ne']
  have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have hsqrt0_pos : 0 < Real.sqrt X0 := Real.sqrt_pos.mpr hX0pos
  calc Real.log X / Real.sqrt X
      ≤ (Real.log X0 * u) / (Real.sqrt X0 * u) := by
          rw [← hsqrtX]
          exact div_le_div_of_nonneg_right hlogX hsqrt_pos.le
    _ = Real.log X0 / Real.sqrt X0 := by field_simp [hu_pos.ne', hsqrt0_pos.ne']
    _ ≤ x0_hi / Real.sqrt X0 := div_le_div_of_nonneg_right hx0 hsqrt0_pos.le

private lemma pi60_le_of_params_q4 (R : Finset ℕ) (hR : ∀ r ∈ R, r < 60)
    (X0 : ℕ) (hX0_10 : 10 ≤ X0) (X : ℕ) (hX : X0 ≤ X)
    (x0_lo x0_hi logx0_hi eps1 C_target : ℝ)
    (hx0_lo_2 : 2 ≤ x0_lo) (hx0_lo : x0_lo ≤ Real.log (X0 : ℝ))
    (hx0_hi : Real.log (X0 : ℝ) ≤ x0_hi)
    (hlogx0 : Real.log x0_lo ≤ logx0_hi)
    (hb_neg : (1 / 2 : ℝ) - 7 / 5 - (logx0_hi - 1) / 2 ≤ 0)
    (hL_pos_c : 0 < (4 / 15 : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / x0_lo) +
      ((1 / 2 : ℝ) - 7 / 5 - (logx0_hi - 1) / 2) / x0_lo))
    (heps1_pos : 0 < eps1) (heps1 : x0_hi / (X0 : ℝ) ≤ eps1 ^ 2)
    (hS_min : 44 ≤ (1 : ℝ) / eps1)
    (hC : (R.card : ℝ) / (60 * ((4 / 15 : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / x0_lo) +
      ((1 / 2 : ℝ) - 7 / 5 - (logx0_hi - 1) / 2) / x0_lo))) +
      (1 / 225 : ℝ) * (R.card : ℝ) +
      (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * eps1 +
      64 * (R.card : ℝ) * eps1 ^ 2 ≤ C_target) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) ≤
      C_target * (X : ℝ) / Real.log (X : ℝ) := by
  have hX0R : (10 : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hX0_10
  have hXR : (X0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog_ge : x0_lo ≤ Real.log (X : ℝ) := hx0_lo.trans (Real.log_le_log (by linarith) hXR)
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hx0_hi_nn : 0 ≤ x0_hi := (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (X0 : ℝ))).trans hx0_hi
  have hlog_sqrt := log_div_sqrt_le hX0R hXR hx0_hi
  have hlog_div_X : Real.log (X : ℝ) / (X : ℝ) ≤ eps1 ^ 2 := by
    have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    have hsq0 : Real.sqrt (X0 : ℝ) * Real.sqrt (X0 : ℝ) = (X0 : ℝ) := Real.mul_self_sqrt (by linarith)
    have hsqrt_le : Real.sqrt (X0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hXR
    have h1 : Real.log (X : ℝ) / (X : ℝ) =
        (Real.log (X : ℝ) / Real.sqrt (X : ℝ)) / Real.sqrt (X : ℝ) := by
      rw [div_div, hsqX]
    have h2 : (x0_hi / Real.sqrt (X0 : ℝ)) / Real.sqrt (X0 : ℝ) = x0_hi / (X0 : ℝ) := by
      rw [div_div, hsq0]
    rw [h1]
    calc (Real.log (X : ℝ) / Real.sqrt (X : ℝ)) / Real.sqrt (X : ℝ)
        ≤ (x0_hi / Real.sqrt (X0 : ℝ)) / Real.sqrt (X : ℝ) :=
          div_le_div_of_nonneg_right hlog_sqrt (Real.sqrt_nonneg _)
      _ ≤ (x0_hi / Real.sqrt (X0 : ℝ)) / Real.sqrt (X0 : ℝ) :=
          div_le_div_of_nonneg_left (div_nonneg hx0_hi_nn (Real.sqrt_nonneg _))
            (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
      _ = x0_hi / (X0 : ℝ) := h2
      _ ≤ eps1 ^ 2 := heps1
  let S := Real.sqrt ((X : ℝ) / Real.log (X : ℝ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos hXpos hlog_pos)
  have hS_sq : S ^ 2 = (X : ℝ) / Real.log (X : ℝ) := Real.sq_sqrt (div_pos hXpos hlog_pos).le
  have hinvS : 1 / S ≤ eps1 := by
    have h1 : (1 / S) ^ 2 ≤ eps1 ^ 2 := by
      rw [div_pow, one_pow, hS_sq, one_div_div]
      exact hlog_div_X
    have h1nn : 0 ≤ 1 / S := by positivity
    nlinarith [sq_nonneg (eps1 - 1 / S)]
  have hS_44 : 44 ≤ S := by
    have : (1 / eps1) ≤ S := by
      rw [div_le_iff₀ heps1_pos]
      have := mul_le_mul_of_nonneg_right hinvS hS_pos.le
      rw [one_div_mul_cancel hS_pos.ne'] at this
      linarith
    linarith
  let z := Nat.floor ((1 / 4 : ℝ) * S)
  have hz_11 : (11 : ℝ) ≤ (1 / 4 : ℝ) * S := by linarith
  have hz_10 : 10 ≤ z := by
    have h11 : 11 ≤ z := Nat.le_floor hz_11
    omega
  have hz_1 : 1 ≤ z := by omega
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)
  let L : ℝ := ∑ d ∈ D, (1 / (d.totient : ℝ))
  have hsel := selberg_pi60_le R hR X z hz_1
  change (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) ≤
      (z : ℝ) + (R.card : ℝ) * (X : ℝ) / (60 * L) + (R.card : ℝ) * (D.card : ℝ) ^ 2 at hsel
  have hL_an : Real.log ((z : ℝ) + 1) + 1 / 2 ≤ (15 / 4 : ℝ) * L := analytic_L_lower hz_10
  have hx0_pos : 0 < x0_lo := by linarith
  have hlog_log_le : Real.log (Real.log (X : ℝ)) ≤ logx0_hi - 1 + Real.log (X : ℝ) / x0_lo := by
    have htan := Real.log_le_sub_one_of_pos (div_pos hlog_pos hx0_pos)
    rw [Real.log_div hlog_pos.ne' hx0_pos.ne'] at htan
    linarith
  have hlog4 : Real.log (4 : ℝ) < 7 / 5 :=
    log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
  have hlog_z1 : Real.log ((1 / 4 : ℝ) * S) ≤ Real.log ((z : ℝ) + 1) := by
    refine Real.log_le_log (by positivity) ?_
    exact (Nat.lt_floor_add_one ((1 / 4 : ℝ) * S)).le
  have hlog_S4 : Real.log ((1 / 4 : ℝ) * S) =
      -Real.log (4 : ℝ) + (1 / 2 : ℝ) * (Real.log (X : ℝ) - Real.log (Real.log (X : ℝ))) := by
    have h1 : (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
    rw [Real.log_mul (by norm_num) hS_pos.ne', h1, Real.log_inv]
    have hSlog : Real.log S = (1 / 2 : ℝ) * (Real.log (X : ℝ) - Real.log (Real.log (X : ℝ))) := by
      simp only [S]
      rw [Real.log_sqrt (div_pos hXpos hlog_pos).le, Real.log_div hXpos.ne' hlog_pos.ne']
      ring
    rw [hSlog]
  let b_const := (1 / 2 : ℝ) - 7 / 5 - (logx0_hi - 1) / 2
  let L_coef := (4 / 15 : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / x0_lo) + b_const / x0_lo)
  have hL_ge : L_coef * Real.log (X : ℝ) ≤ L := by
    have h15_4 : (1 / 2 : ℝ) * (1 - 1 / x0_lo) * Real.log (X : ℝ) + b_const ≤ (15 / 4 : ℝ) * L := by
      have hsub : -7 / 5 + (1 / 2 : ℝ) * (Real.log (X : ℝ) - (logx0_hi - 1 + Real.log (X : ℝ) / x0_lo)) +
          1 / 2 ≤ Real.log ((z : ℝ) + 1) + 1 / 2 := by
        linarith [hlog4, hlog_z1, hlog_S4, hlog_log_le]
      calc (1 / 2 : ℝ) * (1 - 1 / x0_lo) * Real.log (X : ℝ) + b_const
          = -7 / 5 + (1 / 2 : ℝ) * (Real.log (X : ℝ) - (logx0_hi - 1 + Real.log (X : ℝ) / x0_lo)) + 1 / 2 := by
            simp only [b_const]; ring
        _ ≤ Real.log ((z : ℝ) + 1) + 1 / 2 := hsub
        _ ≤ (15 / 4 : ℝ) * L := hL_an
    have hb_mul : (b_const / x0_lo) * Real.log (X : ℝ) ≤ b_const := by
      have hdiv : 1 ≤ Real.log (X : ℝ) / x0_lo := (one_le_div hx0_pos).mpr hlog_ge
      have hneg : b_const * (Real.log (X : ℝ) / x0_lo) ≤ b_const * 1 :=
        mul_le_mul_of_nonpos_left hdiv hb_neg
      simpa [div_mul_eq_mul_div, mul_div_assoc] using hneg
    have hcomb : (15 / 4 : ℝ) * L_coef * Real.log (X : ℝ) ≤ (15 / 4 : ℝ) * L := by
      have heq : (15 / 4 : ℝ) * L_coef * Real.log (X : ℝ) =
          (1 / 2 : ℝ) * (1 - 1 / x0_lo) * Real.log (X : ℝ) + (b_const / x0_lo) * Real.log (X : ℝ) := by
        simp only [L_coef]; ring
      linarith
    linarith
  have hmain_term : (R.card : ℝ) * (X : ℝ) / (60 * L) ≤ ((R.card : ℝ) / (60 * L_coef)) * S ^ 2 := by
    have hL_pos : 0 < L := by
      have : 0 < L_coef * Real.log (X : ℝ) := mul_pos hL_pos_c hlog_pos
      linarith
    rw [hS_sq]
    have h1 : (R.card : ℝ) * (X : ℝ) / (60 * L) ≤ (R.card : ℝ) * (X : ℝ) / (60 * (L_coef * Real.log (X : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    calc (R.card : ℝ) * (X : ℝ) / (60 * L)
        ≤ (R.card : ℝ) * (X : ℝ) / (60 * (L_coef * Real.log (X : ℝ))) := h1
      _ = ((R.card : ℝ) / (60 * L_coef)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
  have hz_le : (z : ℝ) ≤ (1 / 4 : ℝ) * S := Nat.floor_le (by positivity)
  have hD_le : (D.card : ℝ) ≤ (1 / 15 : ℝ) * S + 8 := by
    have hc := card_D_le z
    have hdiv30 : ((z / 30 : ℕ) : ℝ) ≤ (z : ℝ) / 30 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self z 30
    have h1 : (D.card : ℝ) ≤ 8 * ((z : ℝ) / 30 + 1) := by
      have hcr : (D.card : ℝ) ≤ 8 * (((z / 30 : ℕ) : ℝ) + 1) := by exact_mod_cast hc
      linarith
    linarith
  have hD_nn : (0 : ℝ) ≤ (D.card : ℝ) := by positivity
  have hR_nn : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
  have hD_sq : (D.card : ℝ) ^ 2 ≤ (1 / 225 : ℝ) * S ^ 2 + (16 / 15 : ℝ) * S + 64 := by
    have hsq : (D.card : ℝ) ^ 2 ≤ ((1 / 15 : ℝ) * S + 8) ^ 2 :=
      pow_le_pow_left₀ hD_nn hD_le 2
    linarith [show ((1 / 15 : ℝ) * S + 8) ^ 2 = (1 / 225 : ℝ) * S ^ 2 + (16 / 15 : ℝ) * S + 64 by ring]
  have herr_term : (z : ℝ) + (R.card : ℝ) * (D.card : ℝ) ^ 2 ≤
      ((1 / 225 : ℝ) * (R.card : ℝ)) * S ^ 2 +
      (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * S + 64 * (R.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hD_sq hR_nn
    calc (z : ℝ) + (R.card : ℝ) * (D.card : ℝ) ^ 2
        ≤ (1 / 4 : ℝ) * S + (R.card : ℝ) * ((1 / 225 : ℝ) * S ^ 2 + (16 / 15 : ℝ) * S + 64) :=
          add_le_add hz_le hmul
      _ = ((1 / 225 : ℝ) * (R.card : ℝ)) * S ^ 2 +
            (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * S + 64 * (R.card : ℝ) := by ring
  have hS_bound : S ≤ eps1 * S ^ 2 := by
    calc S = (1 / S) * S ^ 2 := by field_simp [hS_pos.ne']
      _ ≤ eps1 * S ^ 2 := mul_le_mul_of_nonneg_right hinvS (sq_nonneg S)
  have h1_bound : (1 : ℝ) ≤ eps1 ^ 2 * S ^ 2 := by
    have h1 : (1 / S) ^ 2 ≤ eps1 ^ 2 := pow_le_pow_left₀ (by positivity) hinvS 2
    calc (1 : ℝ) = (1 / S) ^ 2 * S ^ 2 := by field_simp [hS_pos.ne']
      _ ≤ eps1 ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg S)
  have hcoef1 : (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * S ≤
      (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * eps1 * S ^ 2 := by
    have hc1 := mul_le_mul_of_nonneg_left hS_bound (by positivity : (0 : ℝ) ≤ 1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ))
    linarith only [hc1]
  have hcoef2 : 64 * (R.card : ℝ) ≤ 64 * (R.card : ℝ) * eps1 ^ 2 * S ^ 2 := by
    have hc2 := mul_le_mul_of_nonneg_left h1_bound (by positivity : (0 : ℝ) ≤ 64 * (R.card : ℝ))
    linarith only [hc2]
  have herr_S2 : (z : ℝ) + (R.card : ℝ) * (D.card : ℝ) ^ 2 ≤
      ((1 / 225 : ℝ) * (R.card : ℝ) + (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * eps1 +
        64 * (R.card : ℝ) * eps1 ^ 2) * S ^ 2 := by
    calc (z : ℝ) + (R.card : ℝ) * (D.card : ℝ) ^ 2
        ≤ ((1 / 225 : ℝ) * (R.card : ℝ)) * S ^ 2 +
            (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * S + 64 * (R.card : ℝ) := herr_term
      _ ≤ ((1 / 225 : ℝ) * (R.card : ℝ)) * S ^ 2 +
            (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * eps1 * S ^ 2 +
            64 * (R.card : ℝ) * eps1 ^ 2 * S ^ 2 := add_le_add (add_le_add le_rfl hcoef1) hcoef2
      _ = ((1 / 225 : ℝ) * (R.card : ℝ) + (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * eps1 +
            64 * (R.card : ℝ) * eps1 ^ 2) * S ^ 2 := by ring
  have hcomb_S2 : (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) ≤ C_target * S ^ 2 := by
    have hstep1 : (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) ≤
        ((R.card : ℝ) / (60 * L_coef) + (1 / 225 : ℝ) * (R.card : ℝ) +
          (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * eps1 +
          64 * (R.card : ℝ) * eps1 ^ 2) * S ^ 2 := by
      calc (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ)
          ≤ (z : ℝ) + (R.card : ℝ) * (X : ℝ) / (60 * L) + (R.card : ℝ) * (D.card : ℝ) ^ 2 := hsel
        _ = (R.card : ℝ) * (X : ℝ) / (60 * L) + ((z : ℝ) + (R.card : ℝ) * (D.card : ℝ) ^ 2) := by ring
        _ ≤ ((R.card : ℝ) / (60 * L_coef)) * S ^ 2 +
              ((1 / 225 : ℝ) * (R.card : ℝ) + (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * eps1 +
                64 * (R.card : ℝ) * eps1 ^ 2) * S ^ 2 := add_le_add hmain_term herr_S2
        _ = ((R.card : ℝ) / (60 * L_coef) + (1 / 225 : ℝ) * (R.card : ℝ) +
              (1 / 4 + (16 / 15 : ℝ) * (R.card : ℝ)) * eps1 +
              64 * (R.card : ℝ) * eps1 ^ 2) * S ^ 2 := by ring
    exact hstep1.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg S))
  calc (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ)
      ≤ C_target * S ^ 2 := hcomb_S2
    _ = C_target * (X : ℝ) / Real.log (X : ℝ) := by rw [hS_sq]; ring


private lemma pi60_4_le_10_pow_7 (R4 : Finset ℕ) (hR4 : ∀ r ∈ R4, r < 60) (hR4_4 : R4.card = 4) (X : ℕ) (hX : 10 ^ 7 ≤ X) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧
      p % 60 ∈ R4)).card : ℝ) ≤
      (29 / 40 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hx0_lo : (161 / 10 : ℝ) ≤ Real.log ((10 ^ 7 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
  have hx0_hi : Real.log ((10 ^ 7 : ℕ) : ℝ) ≤ 371 / 23 := by
    have h53 : Real.log (10 : ℝ) < 53 / 23 := log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
  have hlogx0 : Real.log (161 / 10 : ℝ) ≤ 14 / 5 :=
    (log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le
  exact pi60_le_of_params_q4 R4 hR4 (10 ^ 7) (by norm_num) X hX
    (161 / 10) (371 / 23) (14 / 5) (1 / 780) (29 / 40)
    (by norm_num) hx0_lo hx0_hi hlogx0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num)

private lemma pi60_4_le_10_pow_8 (R4 : Finset ℕ) (hR4 : ∀ r ∈ R4, r < 60) (hR4_4 : R4.card = 4) (X : ℕ) (hX : 10 ^ 8 ≤ X) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧
      p % 60 ∈ R4)).card : ℝ) ≤
      (139 / 200 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hx0_lo : (92 / 5 : ℝ) ≤ Real.log ((10 ^ 8 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
  have hx0_hi : Real.log ((10 ^ 8 : ℕ) : ℝ) ≤ 424 / 23 := by
    have h53 : Real.log (10 : ℝ) < 53 / 23 := log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
  have hlogx0 : Real.log (92 / 5 : ℝ) ≤ 73 / 25 :=
    (log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le
  exact pi60_le_of_params_q4 R4 hR4 (10 ^ 8) (by norm_num) X hX
    (92 / 5) (424 / 23) (73 / 25) (1 / 2300) (139 / 200)
    (by norm_num) hx0_lo hx0_hi hlogx0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num)

private lemma pi60_4_le_10_pow_10 (R4 : Finset ℕ) (hR4 : ∀ r ∈ R4, r < 60) (hR4_4 : R4.card = 4) (X : ℕ) (hX : 10 ^ 10 ≤ X) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧
      p % 60 ∈ R4)).card : ℝ) ≤
      (33 / 50 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hx0_lo : (23 : ℝ) ≤ Real.log ((10 ^ 10 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
  have hx0_hi : Real.log ((10 ^ 10 : ℕ) : ℝ) ≤ 530 / 23 := by
    have h53 : Real.log (10 : ℝ) < 53 / 23 := log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
  have hlogx0 : Real.log (23 : ℝ) ≤ 16 / 5 :=
    (log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le
  exact pi60_le_of_params_q4 R4 hR4 (10 ^ 10) (by norm_num) X hX
    23 (530 / 23) (16 / 5) (1 / 20000) (33 / 50)
    (by norm_num) hx0_lo hx0_hi hlogx0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num)

private lemma pi60_4_le_10_pow_14 (R4 : Finset ℕ) (hR4 : ∀ r ∈ R4, r < 60) (hR4_4 : R4.card = 4) (X : ℕ) (hX : 10 ^ 14 ≤ X) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧
      p % 60 ∈ R4)).card : ℝ) ≤
      (31 / 50 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hx0_lo : (161 / 5 : ℝ) ≤ Real.log ((10 ^ 14 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
  have hx0_hi : Real.log ((10 ^ 14 : ℕ) : ℝ) ≤ 742 / 23 := by
    have h53 : Real.log (10 : ℝ) < 53 / 23 := log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
  have hlogx0 : Real.log (161 / 5 : ℝ) ≤ 7 / 2 :=
    (log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le
  exact pi60_le_of_params_q4 R4 hR4 (10 ^ 14) (by norm_num) X hX
    (161 / 5) (742 / 23) (7 / 2) (1 / 1700000) (31 / 50)
    (by norm_num) hx0_lo hx0_hi hlogx0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num)

private lemma pi60_4_le_10_pow_20 (R4 : Finset ℕ) (hR4 : ∀ r ∈ R4, r < 60) (hR4_4 : R4.card = 4) (X : ℕ) (hX : 10 ^ 20 ≤ X) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧
      p % 60 ∈ R4)).card : ℝ) ≤
      (59 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hx0_lo : (46 : ℝ) ≤ Real.log ((10 ^ 20 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
  have hx0_hi : Real.log ((10 ^ 20 : ℕ) : ℝ) ≤ 1060 / 23 := by
    have h53 : Real.log (10 : ℝ) < 53 / 23 := log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
  have hlogx0 : Real.log (46 : ℝ) ≤ 39 / 10 :=
    (log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le
  exact pi60_le_of_params_q4 R4 hR4 (10 ^ 20) (by norm_num) X hX
    46 (1060 / 23) (39 / 10) (1 / 1400000000) (59 / 100)
    (by norm_num) hx0_lo hx0_hi hlogx0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num)

private lemma pi60_4_le_10_pow_40 (R4 : Finset ℕ) (hR4 : ∀ r ∈ R4, r < 60) (hR4_4 : R4.card = 4) (X : ℕ) (hX : 10 ^ 40 ≤ X) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧
      p % 60 ∈ R4)).card : ℝ) ≤
      (14 / 25 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hx0_lo : (92 : ℝ) ≤ Real.log ((10 ^ 40 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
  have hx0_hi : Real.log ((10 ^ 40 : ℕ) : ℝ) ≤ 2120 / 23 := by
    have h53 : Real.log (10 : ℝ) < 53 / 23 := log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
  have hlogx0 : Real.log (92 : ℝ) ≤ 23 / 5 :=
    (log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le
  exact pi60_le_of_params_q4 R4 hR4 (10 ^ 40) (by norm_num) X hX
    92 (2120 / 23) (23 / 5) (1 / 10000000000000000000) (14 / 25)
    (by norm_num) hx0_lo hx0_hi hlogx0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num)


private lemma prime_le_100_cases {q : ℕ} (hq : q.Prime) (hq100 : q ≤ 100) :
    q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  have hlt : q < 101 := by omega
  interval_cases q <;> first | exact absurd hq (by decide) | decide

private lemma prime_le_97_gt6_cases {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h97 : p ≤ 97) :
    p ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  have hlt : p < 98 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | decide

private lemma prime_gt_5_mod60_mem_R16 {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    p % 60 ∈ ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ) := by
  have hcop60 : Nat.Coprime p 60 := by
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    have : p ≤ 60 := Nat.le_of_dvd (by decide) hd
    have hdiv60 : 60 % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have hlt61 : p < 61 := by omega
    interval_cases p <;> first | exact absurd hp (by decide) | omega
  have hmod_cop : Nat.Coprime (p % 60) 60 := by
    change Nat.gcd (p % 60) 60 = 1
    rw [← Nat.gcd_rec 60 p, Nat.gcd_comm]
    exact hcop60
  have hfilter : (Finset.range 60).filter (fun r => Nat.Coprime r 60) =
      ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ) := by decide
  rw [← hfilter, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.mod_lt p (by decide), hmod_cop⟩


private lemma data_10k_all :
    1226 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
      p % 60 ∈ ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ))).card ∧
    (307 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
        p % 60 ∈ ({11, 23, 47, 59} : Finset ℕ))).card ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ ({11, 23, 47, 59} : Finset ℕ)) →
        ∑ p ∈ S, (1 / (p : ℝ)) ≤ (368796 : ℝ) / 1000000) ∧
    (311 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
        p % 60 ∈ ({7, 19, 31, 43} : Finset ℕ))).card ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ ({7, 19, 31, 43} : Finset ℕ)) →
        ∑ p ∈ S, (1 / (p : ℝ)) ≤ (456551 : ℝ) / 1000000) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 100 < p ∧ p ≤ 10000) →
      ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ (682664 : ℝ) / 1000000) := by
  let p7 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
  let noDiv (n : ℕ) : Bool := p7.foldr (fun q r => q * q > n || (n % q != 0 && r)) true
  let isP7 (n : ℕ) : Bool := 7 ≤ n && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && noDiv n
  let r3f (n : ℕ) : Bool := let m := n % 60; m == 7 || m == 19 || m == 31 || m == 43
  let r4f (n : ℕ) : Bool := let m := n % 60; m == 11 || m == 23 || m == 47 || m == 59
  let step1 (n : ℕ) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    if isP7 n then
      let m := n % 60
      let r3 := m == 7 || m == 19 || m == 31 || m == 43
      let r4 := m == 11 || m == 23 || m == 47 || m == 59
      let w := (1000000 + n - 1) / n
      (acc.1 + 1,
       acc.2.1 + (if r4 then 1 else 0),
       acc.2.2.1 + (if r4 then w else 0),
       acc.2.2.2.1 + (if r3 then 1 else 0),
       acc.2.2.2.2.1 + (if r3 then w else 0),
       acc.2.2.2.2.2 + (if 101 ≤ n then (1000000 + n - 2) / (n - 1) else 0))
    else acc
  have hdec : (List.range 100).foldl
      (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc)
      (0, 0, 0, 0, 0, 0) = (1226, 307, 368796, 311, 456551, 682664) := by decide +kernel
  let f1 (n : ℕ) : ℕ := if isP7 n then 1 else 0
  let f2 (n : ℕ) : ℕ := if isP7 n && r4f n then 1 else 0
  let f3 (n : ℕ) : ℕ := if isP7 n && r4f n then (1000000 + n - 1) / n else 0
  let f4 (n : ℕ) : ℕ := if isP7 n && r3f n then 1 else 0
  let f5 (n : ℕ) : ℕ := if isP7 n && r3f n then (1000000 + n - 1) / n else 0
  let f6 (n : ℕ) : ℕ := if isP7 n && decide (101 ≤ n) then (1000000 + n - 2) / (n - 1) else 0
  have hproj_in : ∀ (L : List ℕ) (init : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      (L.foldl (fun acc x => step1 x acc) init).1 = L.foldl (fun a x => a + f1 x) init.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.1 = L.foldl (fun a x => a + f2 x) init.2.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.2.1 = L.foldl (fun a x => a + f3 x) init.2.2.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.2.2.1 = L.foldl (fun a x => a + f4 x) init.2.2.2.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.2.2.2.1 = L.foldl (fun a x => a + f5 x) init.2.2.2.2.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.2.2.2.2 = L.foldl (fun a x => a + f6 x) init.2.2.2.2.2 := by
    intro L
    induction L with
    | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      have hxs := ih (step1 x init)
      have hst : (step1 x init).1 = init.1 + f1 x ∧
          (step1 x init).2.1 = init.2.1 + f2 x ∧
          (step1 x init).2.2.1 = init.2.2.1 + f3 x ∧
          (step1 x init).2.2.2.1 = init.2.2.2.1 + f4 x ∧
          (step1 x init).2.2.2.2.1 = init.2.2.2.2.1 + f5 x ∧
          (step1 x init).2.2.2.2.2 = init.2.2.2.2.2 + f6 x := by
        dsimp only [step1, f1, f2, f3, f4, f5, f6, r4f, r3f]
        by_cases hP : isP7 x = true
        · by_cases hr4 : (x % 60 == 11 || x % 60 == 23 || x % 60 == 47 || x % 60 == 59) = true <;>
            by_cases hr3 : (x % 60 == 7 || x % 60 == 19 || x % 60 == 31 || x % 60 == 43) = true <;>
            by_cases h101 : 101 ≤ x <;> simp [hP, hr4, hr3, h101]
        · simp [hP]
      rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2] at hxs
      exact hxs
  have hproj_out : ∀ (B : List ℕ) (init : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f1 (100 * b + i + 1)) a) init.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f2 (100 * b + i + 1)) a) init.2.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.2.1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f3 (100 * b + i + 1)) a) init.2.2.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.2.2.1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f4 (100 * b + i + 1)) a) init.2.2.2.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.2.2.2.1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f5 (100 * b + i + 1)) a) init.2.2.2.2.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.2.2.2.2 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f6 (100 * b + i + 1)) a) init.2.2.2.2.2 := by
    intro B
    induction B with
    | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons b bs ih =>
      intro init
      simp only [List.foldl_cons]
      have hbs := ih ((List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) init)
      have hmap : ∀ (g : ℕ → ℕ) (L : List ℕ) (a0 : ℕ),
          (L.map (fun i => 100 * b + i + 1)).foldl (fun a x => a + g x) a0 =
          L.foldl (fun a i => a + g (100 * b + i + 1)) a0 := by
        intro g L
        induction L with
        | nil => intro _; rfl
        | cons z zs ihL => intro a0; simp [ihL]
      have hin := hproj_in ((List.range 100).map (fun i => 100 * b + i + 1)) init
      have hfold_lmap : ∀ (acc0 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
          ((List.range 100).map (fun i => 100 * b + i + 1)).foldl (fun acc x => step1 x acc) acc0 =
          (List.range 100).foldl (fun acc i => step1 (100 * b + i + 1) acc) acc0 := by
        have hgen : ∀ (L : List ℕ) (acc0 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
            (L.map (fun i => 100 * b + i + 1)).foldl (fun acc x => step1 x acc) acc0 =
            L.foldl (fun acc i => step1 (100 * b + i + 1) acc) acc0 := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons z zs ihz => intro a0; simp [ihz]
        exact hgen (List.range 100)
      rw [hfold_lmap] at hin
      rw [hmap f1, hmap f2, hmap f3, hmap f4, hmap f5, hmap f6] at hin
      rw [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2] at hbs
      exact hbs
  have hfold_inner : ∀ (h : ℕ → ℕ) (a k init : ℕ),
      (List.range k).foldl (fun acc i => acc + h (a + i)) init = init + ∑ n ∈ Finset.Ico a (a + k), h n := by
    intro h a k
    induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, ih]
      have hsplit : Finset.Ico a (a + (k + 1)) = insert (a + k) (Finset.Ico a (a + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp; ring
  have hfold_outer : ∀ (h : ℕ → ℕ) (m init : ℕ),
      (List.range m).foldl (fun acc b => (List.range 100).foldl (fun acc2 i => acc2 + h (100 * b + i + 1)) acc) init =
        init + ∑ n ∈ Finset.Ico 1 (100 * m + 1), h n := by
    intro h m
    induction m with
    | zero => intro init; simp
    | succ m ih =>
      intro init
      rw [List.range_succ (n := m), List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      have hin := hfold_inner h (100 * m + 1) 100 (init + ∑ n ∈ Finset.Ico 1 (100 * m + 1), h n)
      have hrew : (List.range 100).foldl (fun acc2 i => acc2 + h (100 * m + i + 1))
          (init + ∑ n ∈ Finset.Ico 1 (100 * m + 1), h n) =
          (List.range 100).foldl (fun acc2 i => acc2 + h (100 * m + 1 + i))
          (init + ∑ n ∈ Finset.Ico 1 (100 * m + 1), h n) := by
        congr 1; ext acc2 i; ring_nf
      rw [hrew, hin]
      have hsplit : Finset.Ico 1 (100 * (m + 1) + 1) =
          Finset.Ico 1 (100 * m + 1) ∪ Finset.Ico (100 * m + 1) (100 * m + 1 + 100) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 (100 * m + 1)) (Finset.Ico (100 * m + 1) (100 * m + 1 + 100)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      ring
  have hp_proj := hproj_out (List.range 100) (0, 0, 0, 0, 0, 0)
  rw [hdec] at hp_proj
  have hIco_eq : Finset.Ico 1 (100 * 100 + 1) = Finset.Icc 1 10000 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum_f1 : ∑ n ∈ Finset.Icc 1 10000, f1 n = 1226 := by
    have := (hfold_outer f1 100 0).symm.trans hp_proj.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f2 : ∑ n ∈ Finset.Icc 1 10000, f2 n = 307 := by
    have := (hfold_outer f2 100 0).symm.trans hp_proj.2.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f3 : ∑ n ∈ Finset.Icc 1 10000, f3 n = 368796 := by
    have := (hfold_outer f3 100 0).symm.trans hp_proj.2.2.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f4 : ∑ n ∈ Finset.Icc 1 10000, f4 n = 311 := by
    have := (hfold_outer f4 100 0).symm.trans hp_proj.2.2.2.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f5 : ∑ n ∈ Finset.Icc 1 10000, f5 n = 456551 := by
    have := (hfold_outer f5 100 0).symm.trans hp_proj.2.2.2.2.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f6 : ∑ n ∈ Finset.Icc 1 10000, f6 n = 682664 := by
    have := (hfold_outer f6 100 0).symm.trans hp_proj.2.2.2.2.2.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hnoDiv_iff : ∀ n : ℕ, noDiv n = true ↔ ∀ q ∈ p7, q * q > n ∨ n % q ≠ 0 := by
    intro n
    dsimp only [noDiv]
    have hgen : ∀ L : List ℕ, L.Pairwise (· ≤ ·) →
        (L.foldr (fun q r => decide (q * q > n) || (n % q != 0 && r)) true = true ↔
          ∀ q ∈ L, q * q > n ∨ n % q ≠ 0) := by
      intro L hL
      induction L with
      | nil => simp
      | cons q qs ih =>
        rw [List.pairwise_cons] at hL
        simp only [List.foldr_cons, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
          ne_eq, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp, ih hL.2]
        constructor
        · rintro (hgt | ⟨hne, hrest⟩)
          · refine ⟨Or.inl hgt, fun r hr => Or.inl ?_⟩
            have hqr : q ≤ r := hL.1 r hr
            have : q * q ≤ r * r := Nat.mul_le_mul hqr hqr
            omega
          · exact ⟨Or.inr hne, hrest⟩
        · rintro ⟨hgt | hne, hrest⟩
          · exact Or.inl hgt
          · exact Or.inr ⟨hne, hrest⟩
    exact hgen p7 (by decide)
  have hisP7_iff : ∀ p ∈ Finset.Icc 1 10000, isP7 p = true ↔ (p.Prime ∧ 7 ≤ p) := by
    intro p hpIcc
    rw [Finset.mem_Icc] at hpIcc
    have hp10k : p ≤ 10000 := hpIcc.2
    dsimp only [isP7]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, hnoDiv_iff]
    constructor
    · rintro ⟨⟨⟨⟨hp7, hp2⟩, hp3⟩, hp5⟩, hnd⟩
      refine ⟨?_, hp7⟩
      by_contra hnp
      let q := p.minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hq_sq : q * q ≤ p := by
        have := Nat.minFac_sq_le_self (by omega) hnp
        simpa [sq] using this
      have hq_le : q ≤ 100 := by
        by_contra h101
        have : 101 ≤ q := by omega
        have : 10201 ≤ q * q := by nlinarith
        omega
      have hqm : p % q = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
      by_cases hq2 : q = 2
      · exact hp2 (hq2 ▸ hqm)
      · by_cases hq3 : q = 3
        · exact hp3 (hq3 ▸ hqm)
        · by_cases hq5 : q = 5
          · exact hp5 (hq5 ▸ hqm)
          · have hq7 : 7 ≤ q := by
              have := hq_pr.two_le
              by_contra hlt7
              have : q < 7 := by omega
              interval_cases q <;> first | exact absurd hq_pr (by decide) | omega
            have hq97 : q ≤ 97 := by
              by_contra h98
              have : 98 ≤ q := by omega
              interval_cases q <;> exact absurd hq_pr (by decide)
            have hq_fin := prime_le_97_gt6_cases hq_pr hq7 hq97
            have hq_list : q ∈ p7 := by
              simp only [p7, List.mem_cons, List.not_mem_nil, or_false]
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hq_fin
            rcases hnd q hq_list with hgt | hne
            · omega
            · exact hne hqm
    · rintro ⟨hp, hp7⟩
      have hnd2 : p % 2 ≠ 0 := fun h => by
        have : p = 2 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have hnd3 : p % 3 ≠ 0 := fun h => by
        have : p = 3 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have hnd5 : p % 5 ≠ 0 := fun h => by
        have : p = 5 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      refine ⟨⟨⟨⟨hp7, hnd2⟩, hnd3⟩, hnd5⟩, fun q hq => ?_⟩
      have hq7 : 7 ≤ q := by
        have hmem : q ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
          dsimp [p7] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hge : ∀ x ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ), 7 ≤ x := by decide
        exact hge q hmem
      by_cases hgt : q * q > p
      · left; exact hgt
      · right
        have hle : q * q ≤ p := by omega
        have hq_lt : q < p := by nlinarith
        intro hqm
        have hqp : q ∣ p := Nat.dvd_of_mod_eq_zero hqm
        rcases (Nat.dvd_prime hp).mp hqp with hq1 | rfl
        · omega
        · omega
  let R16 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59}
  let R4 : Finset ℕ := {11, 23, 47, 59}
  let R3 : Finset ℕ := {7, 19, 31, 43}
  have hisP7_R16 : ∀ p ∈ Finset.Icc 1 10000, isP7 p = true ↔ (p.Prime ∧ p % 60 ∈ R16) := fun p hpIcc => by
    rw [hisP7_iff p hpIcc]
    constructor
    · rintro ⟨hp, hp7⟩; exact ⟨hp, prime_gt_5_mod60_mem_R16 hp (by omega)⟩
    · rintro ⟨hp, hmod⟩
      refine ⟨hp, ?_⟩
      by_contra hlt7
      have hp6 : p ≤ 6 := by omega
      interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hmod (by decide)
  have hr4_iff : ∀ n : ℕ, r4f n = true ↔ n % 60 ∈ R4 := fun n => by
    dsimp only [r4f, r3f, R4]
    simp only [Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hr3_iff : ∀ n : ℕ, r3f n = true ↔ n % 60 ∈ R3 := fun n => by
    dsimp only [r3f, R3]
    simp only [Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have h16_card : 1226 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R16)).card := by
    rw [Finset.card_filter]
    have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R16 then 1 else 0) =
        ∑ p ∈ Finset.Icc 1 10000, f1 p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [f1]
      by_cases hp1 : p.Prime ∧ p % 60 ∈ R16
      · rw [if_pos hp1, if_pos ((hisP7_R16 p hp).mpr hp1)]
      · rw [if_neg hp1, if_neg (fun h => hp1 ((hisP7_R16 p hp).mp h))]
    rw [hcongr, hsum_f1]
  have hr4_sub_r16 : R4 ⊆ R16 := by decide
  have hr3_sub_r16 : R3 ⊆ R16 := by decide
  let T4 := (Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R4)
  have hT4_card : 307 ≤ T4.card := by
    dsimp only [T4]
    rw [Finset.card_filter]
    have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R4 then 1 else 0) =
        ∑ p ∈ Finset.Icc 1 10000, f2 p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [f2]
      by_cases h : p.Prime ∧ p % 60 ∈ R4
      · have h1 := (hisP7_R16 p hp).mpr ⟨h.1, hr4_sub_r16 h.2⟩
        have h2 := (hr4_iff p).mpr h.2
        simp [h, h1, h2]
      · have hn : ¬ (isP7 p = true ∧ r4f p = true) := fun ⟨h1, h2⟩ =>
          h ⟨((hisP7_R16 p hp).mp h1).1, (hr4_iff p).mp h2⟩
        simp only [Bool.and_eq_true]
        rw [if_neg h, if_neg hn]
    rw [hcongr, hsum_f2]
  have hT4_sum : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ R4) →
      ∑ p ∈ S, (1 / (p : ℝ)) ≤ (368796 : ℝ) / 1000000 := by
    intro S hS
    have hsub : S ⊆ T4 := fun p hpS => by
      obtain ⟨hp, hp10k, hmod⟩ := hS p hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp10k⟩, hp, hmod⟩
    have hsum_le : ∑ p ∈ S, (1 / (p : ℝ)) ≤ ∑ p ∈ T4, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hterm : ∀ p ∈ T4, (1 / (p : ℝ)) ≤ (((1000000 + p - 1) / p : ℕ) : ℝ) / 1000000 := fun p hp => by
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hnat : 1000000 ≤ p * ((1000000 + p - 1) / p) := by
        have hlt := Nat.lt_mul_div_succ (1000000 + p - 1) hp_pos
        have heq : p * ((1000000 + p - 1) / p + 1) = p * ((1000000 + p - 1) / p) + p := by ring
        rw [heq] at hlt
        omega
      have hreal : (1000000 : ℝ) ≤ (p : ℝ) * (((1000000 + p - 1) / p : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ hpR (by norm_num)]
      linarith
    have hT4_nat : ∑ p ∈ T4, (1000000 + p - 1) / p = 368796 := by
      dsimp only [T4]
      rw [Finset.sum_filter]
      have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R4 then (1000000 + p - 1) / p else 0) =
          ∑ p ∈ Finset.Icc 1 10000, f3 p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [f3]
        by_cases h : p.Prime ∧ p % 60 ∈ R4
        · have h1 := (hisP7_R16 p hp).mpr ⟨h.1, hr4_sub_r16 h.2⟩
          have h2 := (hr4_iff p).mpr h.2
          simp [h, h1, h2]
        · have hn : ¬ (isP7 p = true ∧ r4f p = true) := fun ⟨h1, h2⟩ =>
            h ⟨((hisP7_R16 p hp).mp h1).1, (hr4_iff p).mp h2⟩
          simp only [Bool.and_eq_true]
          rw [if_neg h, if_neg hn]
      rw [hcongr, hsum_f3]
    calc ∑ p ∈ S, (1 / (p : ℝ))
        ≤ ∑ p ∈ T4, (1 / (p : ℝ)) := hsum_le
      _ ≤ ∑ p ∈ T4, (((1000000 + p - 1) / p : ℕ) : ℝ) / 1000000 := Finset.sum_le_sum hterm
      _ = (∑ p ∈ T4, (((1000000 + p - 1) / p : ℕ) : ℝ)) / 1000000 := (Finset.sum_div _ _ _).symm
      _ = (368796 : ℝ) / 1000000 := by
          have : (∑ p ∈ T4, (((1000000 + p - 1) / p : ℕ) : ℝ)) = (368796 : ℝ) := by exact_mod_cast hT4_nat
          rw [this]
  let T3 := (Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R3)
  have hT3_card : 311 ≤ T3.card := by
    dsimp only [T3]
    rw [Finset.card_filter]
    have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R3 then 1 else 0) =
        ∑ p ∈ Finset.Icc 1 10000, f4 p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [f4]
      by_cases h : p.Prime ∧ p % 60 ∈ R3
      · have h1 := (hisP7_R16 p hp).mpr ⟨h.1, hr3_sub_r16 h.2⟩
        have h2 := (hr3_iff p).mpr h.2
        simp [h, h1, h2]
      · have hn : ¬ (isP7 p = true ∧ r3f p = true) := fun ⟨h1, h2⟩ =>
          h ⟨((hisP7_R16 p hp).mp h1).1, (hr3_iff p).mp h2⟩
        simp only [Bool.and_eq_true]
        rw [if_neg h, if_neg hn]
    rw [hcongr, hsum_f4]
  have hT3_sum : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ R3) →
      ∑ p ∈ S, (1 / (p : ℝ)) ≤ (456551 : ℝ) / 1000000 := by
    intro S hS
    have hsub : S ⊆ T3 := fun p hpS => by
      obtain ⟨hp, hp10k, hmod⟩ := hS p hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp10k⟩, hp, hmod⟩
    have hsum_le : ∑ p ∈ S, (1 / (p : ℝ)) ≤ ∑ p ∈ T3, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hterm : ∀ p ∈ T3, (1 / (p : ℝ)) ≤ (((1000000 + p - 1) / p : ℕ) : ℝ) / 1000000 := fun p hp => by
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hnat : 1000000 ≤ p * ((1000000 + p - 1) / p) := by
        have hlt := Nat.lt_mul_div_succ (1000000 + p - 1) hp_pos
        have heq : p * ((1000000 + p - 1) / p + 1) = p * ((1000000 + p - 1) / p) + p := by ring
        rw [heq] at hlt
        omega
      have hreal : (1000000 : ℝ) ≤ (p : ℝ) * (((1000000 + p - 1) / p : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ hpR (by norm_num)]
      linarith
    have hT3_nat : ∑ p ∈ T3, (1000000 + p - 1) / p = 456551 := by
      dsimp only [T3]
      rw [Finset.sum_filter]
      have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R3 then (1000000 + p - 1) / p else 0) =
          ∑ p ∈ Finset.Icc 1 10000, f5 p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [f5]
        by_cases h : p.Prime ∧ p % 60 ∈ R3
        · have h1 := (hisP7_R16 p hp).mpr ⟨h.1, hr3_sub_r16 h.2⟩
          have h2 := (hr3_iff p).mpr h.2
          simp [h, h1, h2]
        · have hn : ¬ (isP7 p = true ∧ r3f p = true) := fun ⟨h1, h2⟩ =>
            h ⟨((hisP7_R16 p hp).mp h1).1, (hr3_iff p).mp h2⟩
          simp only [Bool.and_eq_true]
          rw [if_neg h, if_neg hn]
      rw [hcongr, hsum_f5]
    calc ∑ p ∈ S, (1 / (p : ℝ))
        ≤ ∑ p ∈ T3, (1 / (p : ℝ)) := hsum_le
      _ ≤ ∑ p ∈ T3, (((1000000 + p - 1) / p : ℕ) : ℝ) / 1000000 := Finset.sum_le_sum hterm
      _ = (∑ p ∈ T3, (((1000000 + p - 1) / p : ℕ) : ℝ)) / 1000000 := (Finset.sum_div _ _ _).symm
      _ = (456551 : ℝ) / 1000000 := by
          have : (∑ p ∈ T3, (((1000000 + p - 1) / p : ℕ) : ℝ)) = (456551 : ℝ) := by exact_mod_cast hT3_nat
          rw [this]
  let T101 := (Finset.Icc 1 10000).filter (fun p => p.Prime ∧ 101 ≤ p)
  have hT101_sum : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 100 < p ∧ p ≤ 10000) →
      ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ (682664 : ℝ) / 1000000 := by
    intro S hS
    have hsub : S ⊆ T101 := fun p hpS => by
      obtain ⟨hp, hp100, hp10k⟩ := hS p hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp10k⟩, hp, by omega⟩
    have hsum_le : ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ ∑ p ∈ T101, (1 / ((p : ℝ) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
        have hp101 : 101 ≤ p := (Finset.mem_filter.mp hp).2.2
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
        positivity
    have hterm : ∀ p ∈ T101, (1 / ((p : ℝ) - 1)) ≤ (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ) / 1000000 := fun p hp => by
      have hp101 : 101 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hm1_pos : 0 < p - 1 := by omega
      have hm1R : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
        linarith
      have hm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hnat : 1000000 ≤ (p - 1) * ((1000000 + p - 2) / (p - 1)) := by
        have hlt := Nat.lt_mul_div_succ (1000000 + p - 2) hm1_pos
        have heq : (p - 1) * ((1000000 + p - 2) / (p - 1) + 1) =
            (p - 1) * ((1000000 + p - 2) / (p - 1)) + (p - 1) := by ring
        rw [heq] at hlt
        omega
      have hreal : (1000000 : ℝ) ≤ ((p : ℝ) - 1) * (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ) := by
        have : (1000000 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [hm1_cast] at this
      rw [div_le_div_iff₀ hm1R (by norm_num)]
      linarith
    have hT101_nat : ∑ p ∈ T101, (1000000 + p - 2) / (p - 1) = 682664 := by
      dsimp only [T101]
      rw [Finset.sum_filter]
      have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ 101 ≤ p then (1000000 + p - 2) / (p - 1) else 0) =
          ∑ p ∈ Finset.Icc 1 10000, f6 p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [f6]
        by_cases h : p.Prime ∧ 101 ≤ p
        · have h1 := (hisP7_iff p hp).mpr ⟨h.1, by omega⟩
          simp [h, h1]
        · have hn : ¬ (isP7 p = true ∧ 101 ≤ p) := fun ⟨h1, h2⟩ =>
            h ⟨((hisP7_iff p hp).mp h1).1, h2⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [if_neg h, if_neg hn]
      rw [hcongr, hsum_f6]
    calc ∑ p ∈ S, (1 / ((p : ℝ) - 1))
        ≤ ∑ p ∈ T101, (1 / ((p : ℝ) - 1)) := hsum_le
      _ ≤ ∑ p ∈ T101, (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ) / 1000000 := Finset.sum_le_sum hterm
      _ = (∑ p ∈ T101, (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ)) / 1000000 := (Finset.sum_div _ _ _).symm
      _ = (682664 : ℝ) / 1000000 := by
          have : (∑ p ∈ T101, (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ)) = (682664 : ℝ) := by exact_mod_cast hT101_nat
          rw [this]
  exact ⟨h16_card, ⟨hT4_card, hT4_sum⟩, ⟨hT3_card, hT3_sum⟩, hT101_sum⟩



private lemma p60_4_11_10000_data :
    307 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
      p % 60 ∈ ({11, 23, 47, 59} : Finset ℕ))).card ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ ({11, 23, 47, 59} : Finset ℕ)) →
      ∑ p ∈ S, (1 / (p : ℝ)) ≤ (368796 : ℝ) / 1000000 :=
  data_10k_all.2.1

private lemma p60_4_7_10000_data :
    311 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
      p % 60 ∈ ({7, 19, 31, 43} : Finset ℕ))).card ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ ({7, 19, 31, 43} : Finset ℕ)) →
      ∑ p ∈ S, (1 / (p : ℝ)) ≤ (456551 : ℝ) / 1000000 :=
  data_10k_all.2.2.1

private lemma p60_16_10000_data :
    1226 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
      p % 60 ∈ ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ))).card :=
  data_10k_all.1

private lemma primes_101_10000_inv_m1 :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 100 < p ∧ p ≤ 10000) →
      ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ (682664 : ℝ) / 1000000 :=
  data_10k_all.2.2.2


private lemma sum_Ioc_split {f : ℕ → ℝ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ j ∈ Finset.Ioc a c, f j = (∑ j ∈ Finset.Ioc a b, f j) + ∑ j ∈ Finset.Ioc b c, f j := by
  have hunion : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) :=
    Finset.disjoint_left.mpr fun j h1 h2 => by
      rw [Finset.mem_Ioc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Ioc_sub_shift_le (K a b : ℕ) (hKa : K < a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) - (K : ℝ))) ≤
      Real.log (((b : ℝ) - (K : ℝ)) / ((a : ℝ) - (K : ℝ))) := by
  have haK_pos : (0 : ℝ) < (a : ℝ) - (K : ℝ) := by
    have : (K : ℝ) < (a : ℝ) := by exact_mod_cast hKa
    linarith
  have hstep : ∀ j : ℕ, a < j →
      1 / ((j : ℝ) - (K : ℝ)) ≤
        Real.log ((j : ℝ) - (K : ℝ)) - Real.log (((j - 1 : ℕ) : ℝ) - (K : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    have hjK_pos : (0 : ℝ) < (j : ℝ) - (K : ℝ) := by
      have : (a : ℝ) < (j : ℝ) := by exact_mod_cast hj
      linarith
    have hjmK_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) - (K : ℝ) := by
      rw [hjm1]
      have : (a : ℝ) ≤ (j : ℝ) - 1 := by exact_mod_cast (by omega : a ≤ j - 1)
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hjmK_pos hjK_pos)
    rw [Real.log_div hjmK_pos.ne' hjK_pos.ne', hjm1] at hlog
    have hid : (((j : ℝ) - 1 - (K : ℝ)) / ((j : ℝ) - (K : ℝ)) - 1) =
        -(1 / ((j : ℝ) - (K : ℝ))) := by
      field_simp [hjK_pos.ne']; ring
    rw [hjm1]; linarith
  have htele : ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) - (K : ℝ))) ≤
      Real.log ((b : ℝ) - (K : ℝ)) - Real.log ((a : ℝ) - (K : ℝ)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hsplit : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc a b := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hs := hstep (b + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs
      push_cast at hs ⊢
      linarith
  have hbK_pos : (0 : ℝ) < (b : ℝ) - (K : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  rw [Real.log_div hbK_pos.ne' haK_pos.ne']
  exact htele

private lemma sum_Ioc_log_log_le (a b : ℕ) (ha2 : 2 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) * Real.log (10 * (j : ℝ)))) ≤
      Real.log (Real.log (10 * (b : ℝ))) - Real.log (Real.log (10 * (a : ℝ))) := by
  have hstep : ∀ j : ℕ, a < j →
      1 / ((j : ℝ) * Real.log (10 * (j : ℝ))) ≤
        Real.log (Real.log (10 * (j : ℝ))) - Real.log (Real.log (10 * ((j - 1 : ℕ) : ℝ))) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hjm_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    have hlog_j : 0 < Real.log (10 * (j : ℝ)) := by
      have : (20 : ℝ) ≤ 10 * (j : ℝ) := by exact_mod_cast (by omega : 20 ≤ 10 * j)
      exact (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) this)
    have hlog_jm : 0 < Real.log (10 * ((j - 1 : ℕ) : ℝ)) := by
      have : (20 : ℝ) ≤ 10 * ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ 10 * (j - 1))
      exact (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) this)
    have h1 : 1 / (j : ℝ) ≤ Real.log (10 * (j : ℝ)) - Real.log (10 * ((j - 1 : ℕ) : ℝ)) := by
      have ht := Real.log_le_sub_one_of_pos (div_pos hjm_pos hj_pos)
      rw [Real.log_div hjm_pos.ne' hj_pos.ne', hjm1] at ht
      have hdiff : Real.log (10 * (j : ℝ)) - Real.log (10 * ((j : ℝ) - 1)) =
          Real.log (j : ℝ) - Real.log ((j : ℝ) - 1) := by
        have hm1 : (j : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
          linarith
        rw [Real.log_mul (by norm_num) hj_pos.ne', Real.log_mul (by norm_num) hm1]
        ring
      have hid : ((j : ℝ) - 1) / (j : ℝ) - 1 = -(1 / (j : ℝ)) := by field_simp [hj_pos.ne']; ring
      rw [hjm1, hdiff]; linarith
    have h2 : (Real.log (10 * (j : ℝ)) - Real.log (10 * ((j - 1 : ℕ) : ℝ))) / Real.log (10 * (j : ℝ)) ≤
        Real.log (Real.log (10 * (j : ℝ))) - Real.log (Real.log (10 * ((j - 1 : ℕ) : ℝ))) := by
      have ht := Real.log_le_sub_one_of_pos (div_pos hlog_jm hlog_j)
      rw [Real.log_div hlog_jm.ne' hlog_j.ne'] at ht
      have hid : Real.log (10 * ((j - 1 : ℕ) : ℝ)) / Real.log (10 * (j : ℝ)) - 1 =
          -((Real.log (10 * (j : ℝ)) - Real.log (10 * ((j - 1 : ℕ) : ℝ))) / Real.log (10 * (j : ℝ))) := by
        field_simp [hlog_j.ne']; ring
      linarith
    have hdiv1 : 1 / ((j : ℝ) * Real.log (10 * (j : ℝ))) = (1 / (j : ℝ)) / Real.log (10 * (j : ℝ)) := by ring
    rw [hdiv1]
    exact (div_le_div_of_nonneg_right h1 hlog_j.le).trans h2
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hsplit : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : b + 1 ∉ Finset.Ioc a b := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hs := hstep (b + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hs
    push_cast at hs ⊢
    linarith

private lemma tail_fin_sel_bound (R : Finset ℕ) (hR : ∀ r ∈ R, r < 60)
    (q j D P_lim : ℕ) (L_val R_inv : ℝ) (hD : 1 ≤ D)
    (hL_pos : 0 < L_val) (hR_pos : 0 < R_inv)
    (hR_coef : (R.card : ℝ) / 60 = 1 / R_inv)
    (hD_card : ((Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card = P_lim)
    (hD_L : L_val ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
      (1 / (d.totient : ℝ)))
    (hm_gt : D + R.card * P_lim ^ 2 < j)
    (hrank : j ≤ ((Finset.Icc 1 q).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card)
    (hq_pos : 0 < q) :
    1 / (q : ℝ) ≤ 1 / (R_inv * L_val * ((j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2))) := by
  let Dset := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)
  have hsel := selberg_pi60_le R hR q D hD
  have hj_le : (j : ℝ) ≤
      (D : ℝ) + (R.card : ℝ) * (q : ℝ) / (60 * ∑ d ∈ Dset, (1 / (d.totient : ℝ))) +
        (R.card : ℝ) * (Dset.card : ℝ) ^ 2 := by
    have hjR : (j : ℝ) ≤ (((Finset.Icc 1 q).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) := by
      exact_mod_cast hrank
    exact hjR.trans hsel
  have hDset_card : (Dset.card : ℝ) = (P_lim : ℝ) := by exact_mod_cast hD_card
  have hdiv_le : (R.card : ℝ) * (q : ℝ) / (60 * ∑ d ∈ Dset, (1 / (d.totient : ℝ))) ≤
      (q : ℝ) / (R_inv * L_val) := by
    have hrew1 : (R.card : ℝ) * (q : ℝ) / (60 * ∑ d ∈ Dset, (1 / (d.totient : ℝ))) =
        (q : ℝ) * ((R.card : ℝ) / 60) / ∑ d ∈ Dset, (1 / (d.totient : ℝ)) := by ring
    have hrew2 : (q : ℝ) * (1 / R_inv) / ∑ d ∈ Dset, (1 / (d.totient : ℝ)) =
        (q : ℝ) / (R_inv * ∑ d ∈ Dset, (1 / (d.totient : ℝ))) := by ring
    rw [hrew1, hR_coef, hrew2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hD_L hR_pos.le)
  have hj_lt : (D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2 < (j : ℝ) := by
    exact_mod_cast hm_gt
  have hdiff_pos : 0 < (j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2) := by linarith
  have hdiff_le : (j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2) ≤ (q : ℝ) / (R_inv * L_val) := by
    rw [hDset_card] at hj_le
    linarith
  have hmul : R_inv * L_val * ((j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2)) ≤ (q : ℝ) := by
    have := mul_le_mul_of_nonneg_left hdiff_le (mul_pos hR_pos hL_pos).le
    rw [mul_div_cancel₀ _ (mul_pos hR_pos hL_pos).ne'] at this
    exact this
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hden_pos : 0 < R_inv * L_val * ((j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2)) :=
    mul_pos (mul_pos hR_pos hL_pos) hdiff_pos
  exact one_div_le_one_div_of_le hden_pos hmul

private lemma asymp_rank_inv_le_clean (R : Finset ℕ) (X0 : ℕ) (C : ℝ) (hC : 0 < C)
    (hlog : 10 * C ≤ Real.log (X0 : ℝ))
    (hpi : ∀ X, X0 ≤ X →
      (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) ≤
        C * (X : ℝ) / Real.log (X : ℝ))
    {j q : ℕ}
    (hjgt : (((Finset.Icc 1 X0).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) < (j : ℝ))
    (hrank : j ≤ ((Finset.Icc 1 q).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card)
    (hj1 : 1 ≤ j) (hq_pos : 0 < q) :
    1 / (q : ℝ) ≤ C / ((j : ℝ) * Real.log (10 * (j : ℝ))) := by
  have hX0_lt_q : X0 < q := by
    by_contra hnq
    have hq_le : q ≤ X0 := by omega
    have hsub : (Finset.Icc 1 q).filter (fun p => p.Prime ∧ p % 60 ∈ R) ⊆
        (Finset.Icc 1 X0).filter (fun p => p.Prime ∧ p % 60 ∈ R) := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hq_le⟩, hp.2⟩
    have hcard_le : ((Finset.Icc 1 q).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card ≤
        ((Finset.Icc 1 X0).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card := Finset.card_le_card hsub
    have hlt_nat : ((Finset.Icc 1 X0).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card < j := by
      exact_mod_cast hjgt
    omega
  have hpi_q := hpi q hX0_lt_q.le
  have hX0_pos : (0 : ℝ) < (X0 : ℝ) := by
    have : 0 < Real.log (X0 : ℝ) := by linarith
    by_contra hle
    have hX0_0 : X0 = 0 := by
      have : (X0 : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    subst hX0_0
    simp at this
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hX0_le_qR : (X0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hX0_lt_q.le
  have hlog_ge : 10 * C ≤ Real.log (q : ℝ) := hlog.trans (Real.log_le_log hX0_pos hX0_le_qR)
  have hlog_q_pos : 0 < Real.log (q : ℝ) := by linarith
  have hj_le_pi : (j : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) := by
    have : (j : ℝ) ≤ (((Finset.Icc 1 q).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) := by
      exact_mod_cast hrank
    exact this.trans hpi_q
  have hj_logq : (j : ℝ) * Real.log (q : ℝ) ≤ C * (q : ℝ) :=
    (le_div_iff₀ hlog_q_pos).mp hj_le_pi
  have h10j_le_q : 10 * (j : ℝ) ≤ (q : ℝ) := by
    have h1 : (j : ℝ) * (10 * C) ≤ (j : ℝ) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_ge hjR.le
    have h2 : C * (10 * (j : ℝ)) ≤ C * (q : ℝ) := by linarith
    exact le_of_mul_le_mul_left h2 hC
  have h10j_pos : (0 : ℝ) < 10 * (j : ℝ) := by positivity
  have hlog_10j_pos : 0 < Real.log (10 * (j : ℝ)) := by
    have : (10 : ℝ) ≤ 10 * (j : ℝ) := by exact_mod_cast (by omega : 10 ≤ 10 * j)
    exact (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) this)
  have hj_log10j : (j : ℝ) * Real.log (10 * (j : ℝ)) ≤ C * (q : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log h10j_pos h10j_le_q) hjR.le
    exact h1.trans hj_logq
  have hden_pos : 0 < (j : ℝ) * Real.log (10 * (j : ℝ)) := mul_pos hjR hlog_10j_pos
  rw [div_le_div_iff₀ hqR hden_pos]
  linarith

private lemma tail_Ioc_shift_bound (ub : ℕ → ℝ) (K a b p q : ℕ) (coef rhs_hi : ℝ)
    (hKa : K < a) (hab : a ≤ b) (hq : 0 < q) (hcoef : 0 ≤ coef)
    (hub : ∀ j ∈ Finset.Ioc a b, ub j = coef / ((j : ℝ) - (K : ℝ)))
    (hpow : (((b : ℝ) - (K : ℝ)) / ((a : ℝ) - (K : ℝ))) ^ q < (2.718 : ℝ) ^ p)
    (hrhs : coef * ((p : ℝ) / (q : ℝ)) ≤ rhs_hi) :
    ∑ j ∈ Finset.Ioc a b, ub j ≤ rhs_hi := by
  have hsum_eq : ∑ j ∈ Finset.Ioc a b, ub j = coef * ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) - (K : ℝ))) := by
    rw [Finset.sum_congr rfl hub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have haK_pos : (0 : ℝ) < (a : ℝ) - (K : ℝ) := by
    have : (K : ℝ) < (a : ℝ) := by exact_mod_cast hKa
    linarith
  have hbK_pos : (0 : ℝ) < (b : ℝ) - (K : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hlog : Real.log (((b : ℝ) - (K : ℝ)) / ((a : ℝ) - (K : ℝ))) < (p : ℝ) / (q : ℝ) :=
    log_lt_of_pow_lt (div_pos hbK_pos haK_pos) hq hpow
  have h1 := (sum_Ioc_sub_shift_le K a b hKa hab).trans hlog.le
  have h2 := mul_le_mul_of_nonneg_left h1 hcoef
  rw [← hsum_eq] at h2
  exact h2.trans hrhs

private lemma tail_Ioc_loglog_bound (ub : ℕ → ℝ) (a b e1 e2 : ℕ) (C log_diff_hi : ℝ)
    (ha2 : 2 ≤ a) (hab : a ≤ b) (he1 : 0 < e1) (hC : 0 ≤ C)
    (ha_eq : 10 * a = 10 ^ e1) (hb_eq : 10 * b = 10 ^ e2)
    (hub : ∀ j ∈ Finset.Ioc a b, ub j = C / ((j : ℝ) * Real.log (10 * (j : ℝ))))
    (hlog_diff : Real.log ((e2 : ℝ) / (e1 : ℝ)) ≤ log_diff_hi) :
    ∑ j ∈ Finset.Ioc a b, ub j ≤ C * log_diff_hi := by
  have hsum_eq : ∑ j ∈ Finset.Ioc a b, ub j =
      C * ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) * Real.log (10 * (j : ℝ)))) := by
    rw [Finset.sum_congr rfl hub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have haR : (10 : ℝ) * (a : ℝ) = (10 : ℝ) ^ e1 := by exact_mod_cast ha_eq
  have hbR : (10 : ℝ) * (b : ℝ) = (10 : ℝ) ^ e2 := by exact_mod_cast hb_eq
  have hl10_pos : 0 < Real.log 10 := by linarith [log_ten_gt]
  have he1_pos : (0 : ℝ) < (e1 : ℝ) := Nat.cast_pos.mpr he1
  have he2_pos : (0 : ℝ) < (e2 : ℝ) := by
    have : 10 ^ e1 ≤ 10 ^ e2 := by rw [← ha_eq, ← hb_eq]; exact Nat.mul_le_mul_left 10 hab
    have he12 : e1 ≤ e2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp this
    exact Nat.cast_pos.mpr (lt_of_lt_of_le he1 he12)
  have hlog_a : Real.log (10 * (a : ℝ)) = (e1 : ℝ) * Real.log 10 := by rw [haR, Real.log_pow]
  have hlog_b : Real.log (10 * (b : ℝ)) = (e2 : ℝ) * Real.log 10 := by rw [hbR, Real.log_pow]
  have hdiv_log : Real.log (Real.log (10 * (b : ℝ))) - Real.log (Real.log (10 * (a : ℝ))) =
      Real.log ((e2 : ℝ) / (e1 : ℝ)) := by
    rw [hlog_a, hlog_b, ← Real.log_div (mul_pos he2_pos hl10_pos).ne' (mul_pos he1_pos hl10_pos).ne']
    congr 1
    field_simp [hl10_pos.ne']
  have h1 : ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) * Real.log (10 * (j : ℝ)))) ≤ log_diff_hi :=
    (sum_Ioc_log_log_le a b ha2 hab).trans (by rw [hdiv_log]; exact hlog_diff)
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left h1 hC

private lemma tail_Ioc_top_bound_40 (ub : ℕ → ℝ) (X_hi E : ℕ) (C tail_log_hi : ℝ)
    (hE : 40 ≤ E)
    (hXhi_ge : 1000000000000000000000000000000000000000 ≤ X_hi)
    (hXhi_le : X_hi ≤ 1001 * 10 ^ (E - 3))
    (hC : 0 ≤ C)
    (hub : ∀ j ∈ Finset.Ioc 1000000000000000000000000000000000000000 X_hi,
      ub j = C / ((j : ℝ) * Real.log (10 * (j : ℝ))))
    (htail_log : Real.log (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) -
      Real.log (40 * Real.log 10) ≤ tail_log_hi) :
    ∑ j ∈ Finset.Ioc 1000000000000000000000000000000000000000 X_hi, ub j ≤ C * tail_log_hi := by
  have hsum_eq : ∑ j ∈ Finset.Ioc 1000000000000000000000000000000000000000 X_hi, ub j =
      C * ∑ j ∈ Finset.Ioc 1000000000000000000000000000000000000000 X_hi,
        (1 / ((j : ℝ) * Real.log (10 * (j : ℝ)))) := by
    rw [Finset.sum_congr rfl hub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h10a : 10 * (1000000000000000000000000000000000000000 : ℝ) = (10 : ℝ) ^ 40 := by norm_num
  have hlog_lo : Real.log (10 * (1000000000000000000000000000000000000000 : ℝ)) = 40 * Real.log 10 := by
    rw [h10a, Real.log_pow]; norm_num
  have hXhi_mul : (10 : ℝ) * (X_hi : ℝ) ≤ (1001 / 1000 : ℝ) * (10 : ℝ) ^ (E + 1) := by
    have h1 : 10 * X_hi ≤ 10 * (1001 * 10 ^ (E - 3)) := Nat.mul_le_mul_left 10 hXhi_le
    have h1R : (10 : ℝ) * (X_hi : ℝ) ≤ 10 * (1001 * (10 : ℝ) ^ (E - 3)) := by exact_mod_cast h1
    have hpow : (10 : ℝ) ^ (E + 1) = (10 : ℝ) ^ 4 * (10 : ℝ) ^ (E - 3) := by
      rw [← pow_add, show 4 + (E - 3) = E + 1 by omega]
    linarith [hpow]
  have hlog_Xhi_le : Real.log (10 * (X_hi : ℝ)) ≤ ((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000 := by
    have hXpos : (0 : ℝ) < 10 * (X_hi : ℝ) := by
      have : (1 : ℝ) ≤ (X_hi : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : 1 ≤ 1000000000000000000000000000000000000000) hXhi_ge)
      linarith
    have h1 := Real.log_le_log hXpos hXhi_mul
    have h2 : Real.log ((1001 / 1000 : ℝ) * (10 : ℝ) ^ (E + 1)) =
        Real.log (1001 / 1000 : ℝ) + ((E + 1 : ℕ) : ℝ) * Real.log 10 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h3 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1001 / 1000)
      linarith
    linarith
  have hlog_hi : Real.log (Real.log (10 * (X_hi : ℝ))) ≤
      Real.log (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) := by
    have hXhi_log_pos : 0 < Real.log (10 * (X_hi : ℝ)) := by
      have : (20 : ℝ) ≤ 10 * (X_hi : ℝ) := by
        have : (2 : ℝ) ≤ (X_hi : ℝ) := by
          exact_mod_cast (le_trans (by norm_num : 2 ≤ 1000000000000000000000000000000000000000) hXhi_ge)
        linarith
      exact (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) this)
    exact Real.log_le_log hXhi_log_pos hlog_Xhi_le
  have hmain := sum_Ioc_log_log_le 1000000000000000000000000000000000000000 X_hi (by norm_num) hXhi_ge
  push_cast at hmain
  rw [hlog_lo] at hmain
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left (hmain.trans (by linarith [hlog_hi, htail_log])) hC

private lemma tail_log_bound_of_pow_40 (E p q : ℕ) (hq : 0 < q)
    (hpow : ((((E + 1 : ℕ) : ℝ) / 40 + 1 / 92000 : ℝ)) ^ q < (2.718 : ℝ) ^ p) :
    Real.log (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) - Real.log (40 * Real.log 10) ≤
      (p : ℝ) / (q : ℝ) := by
  have hl10 : (23 / 10 : ℝ) < Real.log 10 := log_ten_gt
  have hl10_pos : (0 : ℝ) < Real.log 10 := by linarith
  have hden_pos : (0 : ℝ) < 40 * Real.log 10 := by positivity
  have hnum_pos : (0 : ℝ) < ((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000 := by positivity
  have hratio_le : (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) / (40 * Real.log 10) ≤
      ((E + 1 : ℕ) : ℝ) / 40 + 1 / 92000 := by
    have h1 : (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) / (40 * Real.log 10) =
        ((E + 1 : ℕ) : ℝ) / 40 + 1 / (40000 * Real.log 10) := by
      field_simp [hl10_pos.ne']; ring
    have h2 : 1 / (40000 * Real.log 10) ≤ 1 / 92000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hratio_pos : (0 : ℝ) < (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) / (40 * Real.log 10) :=
    div_pos hnum_pos hden_pos
  have hlog1 : Real.log (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) - Real.log (40 * Real.log 10) =
      Real.log ((((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) / (40 * Real.log 10)) :=
    (Real.log_div hnum_pos.ne' hden_pos.ne').symm
  have hlog2 := Real.log_le_log hratio_pos hratio_le
  have hlog3 := log_lt_of_pow_lt hratio_pos hq (lt_of_le_of_lt (pow_le_pow_left₀ hratio_pos.le hratio_le q) hpow)
  linarith


private lemma selberg_tail_sum_4_le (R4 : Finset ℕ) (hR4 : ∀ r ∈ R4, r < 60) (hR4_4 : R4.card = 4)
    (hT0_ge : 307 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card)
    (X_hi E : ℕ) (hE : 40 ≤ E)
    (hXhi_ge : 1000000000000000000000000000000000000000 ≤ X_hi) (hXhi_le : X_hi ≤ 1001 * 10 ^ (E - 3))
    {P_gt : Finset ℕ} (hP_gt : ∀ p ∈ P_gt, p.Prime ∧ 10000 < p ∧ p % 60 ∈ R4)
    (hm : 307 + P_gt.card ≤ X_hi)
    {tail_log_hi : ℝ}
    (htail_log : Real.log (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) - Real.log (40 * Real.log 10) ≤ tail_log_hi) :
    ∑ p ∈ P_gt, (1 / (p : ℝ)) ≤ (1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * tail_log_hi := by
  have hR4_coef : (R4.card : ℝ) / 60 = 1 / 15 := by
    have : (R4.card : ℝ) = 4 := by exact_mod_cast hR4_4
    rw [this]; norm_num
  have hpi7_lt : (((Finset.Icc 1 (10 ^ 7)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (1000001 : ℝ) := by
    have h1 := (pi60_4_le_10_pow_7 R4 hR4 hR4_4) (10 ^ 7) (le_refl _)
    have hlog : (161 / 10 : ℝ) ≤ Real.log ((10 ^ 7 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
    have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (29 / 40 : ℝ) * ((10 ^ 7 : ℕ) : ℝ))
      (by norm_num) hlog
    have h3 : (29 / 40 : ℝ) * ((10 ^ 7 : ℕ) : ℝ) / (161 / 10) < 1000001 := by norm_num
    exact (h1.trans h2).trans_lt h3
  have hpi8_lt : (((Finset.Icc 1 (10 ^ 8)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (10000001 : ℝ) := by
    have h1 := (pi60_4_le_10_pow_8 R4 hR4 hR4_4) (10 ^ 8) (le_refl _)
    have hlog : (92 / 5 : ℝ) ≤ Real.log ((10 ^ 8 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
    have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (139 / 200 : ℝ) * ((10 ^ 8 : ℕ) : ℝ))
      (by norm_num) hlog
    have h3 : (139 / 200 : ℝ) * ((10 ^ 8 : ℕ) : ℝ) / (92 / 5) < 10000001 := by norm_num
    exact (h1.trans h2).trans_lt h3
  have hpi10_lt : (((Finset.Icc 1 (10 ^ 10)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (1000000001 : ℝ) := by
    have h1 := (pi60_4_le_10_pow_10 R4 hR4 hR4_4) (10 ^ 10) (le_refl _)
    have hlog : (23 : ℝ) ≤ Real.log ((10 ^ 10 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
    have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (33 / 50 : ℝ) * ((10 ^ 10 : ℕ) : ℝ))
      (by norm_num) hlog
    have h3 : (33 / 50 : ℝ) * ((10 ^ 10 : ℕ) : ℝ) / 23 < 1000000001 := by norm_num
    exact (h1.trans h2).trans_lt h3
  have hpi14_lt : (((Finset.Icc 1 (10 ^ 14)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) <
      (10000000000001 : ℝ) := by
    have h1 := (pi60_4_le_10_pow_14 R4 hR4 hR4_4) (10 ^ 14) (le_refl _)
    have hlog : (161 / 5 : ℝ) ≤ Real.log ((10 ^ 14 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
    have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (31 / 50 : ℝ) * ((10 ^ 14 : ℕ) : ℝ))
      (by norm_num) hlog
    have h3 : (31 / 50 : ℝ) * ((10 ^ 14 : ℕ) : ℝ) / (161 / 5) < 10000000000001 := by norm_num
    exact (h1.trans h2).trans_lt h3
  have hpi20_lt : (((Finset.Icc 1 (10 ^ 20)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) <
      (10000000000000000001 : ℝ) := by
    have h1 := (pi60_4_le_10_pow_20 R4 hR4 hR4_4) (10 ^ 20) (le_refl _)
    have hlog : (46 : ℝ) ≤ Real.log ((10 ^ 20 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
    have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (59 / 100 : ℝ) * ((10 ^ 20 : ℕ) : ℝ))
      (by norm_num) hlog
    have h3 : (59 / 100 : ℝ) * ((10 ^ 20 : ℕ) : ℝ) / 46 < 10000000000000000001 := by norm_num
    exact (h1.trans h2).trans_lt h3
  have hpi40_lt : (((Finset.Icc 1 (10 ^ 40)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) <
      (1000000000000000000000000000000000000001 : ℝ) := by
    have h1 := (pi60_4_le_10_pow_40 R4 hR4 hR4_4) (10 ^ 40) (le_refl _)
    have hlog : (92 : ℝ) ≤ Real.log ((10 ^ 40 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
    have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (14 / 25 : ℝ) * ((10 ^ 40 : ℕ) : ℝ))
      (by norm_num) hlog
    have h3 : (14 / 25 : ℝ) * ((10 ^ 40 : ℕ) : ℝ) / 92 < 1000000000000000000000000000000000000001 := by norm_num
    exact (h1.trans h2).trans_lt h3
  let m := P_gt.card
  let q : Fin m ↪o ℕ := P_gt.orderEmbOfFin rfl
  have hsum_eq : ∑ p ∈ P_gt, (1 / (p : ℝ)) = ∑ i : Fin m, (1 / ((q i : ℕ) : ℝ)) := by
    have himg_eq : Finset.univ.image q = P_gt := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem P_gt rfl i
      · rw [Finset.card_image_of_injective _ q.injective, Finset.card_fin]
    rw [← himg_eq, Finset.sum_image (fun i1 _ i2 _ heq => q.injective heq)]
  let ub : ℕ → ℝ := fun j =>
    if j ≤ 800 then (1 : ℝ) / 10000
    else if j ≤ 10000 then (1000000 : ℝ) / (23238330 * ((j : ℝ) - 285))
    else if j ≤ 100000 then (1000000 : ℝ) / (27820335 * ((j : ℝ) - 2600))
    else if j ≤ 1000000 then (1000000 : ℝ) / (32278560 * ((j : ℝ) - 23404))
    else if j ≤ 10000000 then (29 / 40 : ℝ) / ((j : ℝ) * Real.log (10 * (j : ℝ)))
    else if j ≤ 1000000000 then (139 / 200 : ℝ) / ((j : ℝ) * Real.log (10 * (j : ℝ)))
    else if j ≤ 10000000000000 then (33 / 50 : ℝ) / ((j : ℝ) * Real.log (10 * (j : ℝ)))
    else if j ≤ 10000000000000000000 then (31 / 50 : ℝ) / ((j : ℝ) * Real.log (10 * (j : ℝ)))
    else if j ≤ 1000000000000000000000000000000000000000 then (59 / 100 : ℝ) / ((j : ℝ) * Real.log (10 * (j : ℝ)))
    else (14 / 25 : ℝ) / ((j : ℝ) * Real.log (10 * (j : ℝ)))
  have hub_nn : ∀ j : ℕ, 308 ≤ j → 0 ≤ ub j := fun j hj => by
    have hj10 : (2 : ℝ) ≤ 10 * (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ 10 * j)
    have hlog_pos : 0 < Real.log (10 * (j : ℝ)) :=
      (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) hj10)
    dsimp only [ub]
    by_cases h1 : j ≤ 800
    · rw [if_pos h1]; positivity
    rw [if_neg h1]
    by_cases h2 : j ≤ 10000
    · rw [if_pos h2]
      have : (285 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 285 < j)
      have : (0 : ℝ) < (j : ℝ) - 285 := by linarith only [this]
      positivity
    rw [if_neg h2]
    by_cases h3 : j ≤ 100000
    · rw [if_pos h3]
      have : (2600 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 2600 < j)
      have : (0 : ℝ) < (j : ℝ) - 2600 := by linarith only [this]
      positivity
    rw [if_neg h3]
    by_cases h4 : j ≤ 1000000
    · rw [if_pos h4]
      have : (23404 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 23404 < j)
      have : (0 : ℝ) < (j : ℝ) - 23404 := by linarith only [this]
      positivity
    rw [if_neg h4]
    by_cases h5 : j ≤ 10000000
    · rw [if_pos h5]; positivity
    rw [if_neg h5]
    by_cases h6 : j ≤ 1000000000
    · rw [if_pos h6]; positivity
    rw [if_neg h6]
    by_cases h7 : j ≤ 10000000000000
    · rw [if_pos h7]; positivity
    rw [if_neg h7]
    by_cases h8 : j ≤ 10000000000000000000
    · rw [if_pos h8]; positivity
    rw [if_neg h8]
    by_cases h9 : j ≤ 1000000000000000000000000000000000000000
    · rw [if_pos h9]; positivity
    rw [if_neg h9]; positivity
  have hterm_le : ∀ i : Fin m, (1 / ((q i : ℕ) : ℝ)) ≤ ub (308 + (i : ℕ)) := by
    intro i
    let j := 308 + (i : ℕ)
    have hrank : j ≤ ((Finset.Icc 1 (q i)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card := by
      have hq_mem : q i ∈ P_gt := Finset.orderEmbOfFin_mem P_gt rfl i
      obtain ⟨_, hq_gt, _⟩ := hP_gt (q i) hq_mem
      let T0 := (Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R4)
      let Qi : Finset ℕ := (Finset.range ((i : ℕ) + 1)).attach.image
        (fun k => q ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
      have hT0_sub : T0 ⊆ (Finset.Icc 1 (q i)).filter (fun p => p.Prime ∧ p % 60 ∈ R4) := fun p hp => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, hp.1.2.trans hq_gt.le⟩, hp.2⟩
      have hQi_sub : Qi ⊆ (Finset.Icc 1 (q i)).filter (fun p => p.Prime ∧ p % 60 ∈ R4) := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
        have hk_le : (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin P_gt.card) ≤ i :=
          Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))
        obtain ⟨hk_pr, _, hk_mod⟩ := hP_gt (q ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
          (Finset.orderEmbOfFin_mem P_gt rfl _)
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk_pr.one_lt.le, q.monotone hk_le⟩, hk_pr, hk_mod⟩
      have hdisj : Disjoint T0 Qi := Finset.disjoint_left.mpr fun p h1 h2 => by
        rw [Finset.mem_filter, Finset.mem_Icc] at h1
        rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
        obtain ⟨_, hk_gt, _⟩ := hP_gt (q ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
          (Finset.orderEmbOfFin_mem P_gt rfl _)
        omega
      have hQi_card : Qi.card = (i : ℕ) + 1 := by
        have hinj : Function.Injective (fun k : {x // x ∈ Finset.range ((i : ℕ) + 1)} =>
            q ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          intro k1 k2 heq
          have hfk := q.injective heq
          have hv : k1.1 = k2.1 := by simpa using congrArg Fin.val hfk
          exact Subtype.ext hv
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
      have hT0_card : 307 ≤ T0.card := hT0_ge
      calc j = 307 + ((i : ℕ) + 1) := by dsimp [j]; ring
        _ ≤ T0.card + Qi.card := by omega
        _ = (T0 ∪ Qi).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ _ := Finset.card_le_card (Finset.union_subset hT0_sub hQi_sub)
    obtain ⟨hq_pr, hq_gt, _⟩ := hP_gt (q i) (Finset.orderEmbOfFin_mem P_gt rfl i)
    change (1 / ((q i : ℕ) : ℝ)) ≤ ub j
    dsimp only [ub]
    by_cases h1 : j ≤ 800
    · rw [if_pos h1]
      have : (10000 : ℝ) ≤ ((q i : ℕ) : ℝ) := by exact_mod_cast hq_gt.le
      exact one_div_le_one_div_of_le (by norm_num) this
    rw [if_neg h1]
    by_cases h2 : j ≤ 10000
    · rw [if_pos h2]
      have hfin := tail_fin_sel_bound R4 hR4 (q i) j 29 8 (1549222 / 1000000) 15 (by decide)
        (by norm_num) (by norm_num) hR4_coef d29_bound.1 d29_bound.2 (by rw [hR4_4]; omega) hrank hq_pr.pos
      rw [show ((R4.card : ℝ) * ((8 : ℕ) : ℝ) ^ 2) = 4 * 64 by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num,
        show ((29 : ℕ) : ℝ) + 4 * 64 = 285 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 : ℝ) * (1549222 / 1000000) * ((j : ℝ) - 285) = (23238330 * ((j : ℝ) - 285)) / 1000000 by ring,
        one_div_div]
    rw [if_neg h2]
    by_cases h3 : j ≤ 100000
    · rw [if_pos h3]
      have hfin := tail_fin_sel_bound R4 hR4 (q i) j 100 25 (1854689 / 1000000) 15 (by decide)
        (by norm_num) (by norm_num) hR4_coef d100_bound.1 d100_bound.2 (by rw [hR4_4]; omega) hrank hq_pr.pos
      rw [show ((R4.card : ℝ) * ((25 : ℕ) : ℝ) ^ 2) = 4 * 625 by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num,
        show ((100 : ℕ) : ℝ) + 4 * 625 = 2600 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 : ℝ) * (1854689 / 1000000) * ((j : ℝ) - 2600) = (27820335 * ((j : ℝ) - 2600)) / 1000000 by ring,
        one_div_div]
    rw [if_neg h3]
    by_cases h4 : j ≤ 1000000
    · rw [if_pos h4]
      have hfin := tail_fin_sel_bound R4 hR4 (q i) j 300 76 (2151904 / 1000000) 15 (by decide)
        (by norm_num) (by norm_num) hR4_coef d300_bound.1 d300_bound.2 (by rw [hR4_4]; omega) hrank hq_pr.pos
      rw [show ((R4.card : ℝ) * ((76 : ℕ) : ℝ) ^ 2) = 4 * 5776 by rw [show (R4.card : ℝ) = 4 by exact_mod_cast hR4_4]; norm_num,
        show ((300 : ℕ) : ℝ) + 4 * 5776 = 23404 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 : ℝ) * (2151904 / 1000000) * ((j : ℝ) - 23404) = (32278560 * ((j : ℝ) - 23404)) / 1000000 by ring,
        one_div_div]
    rw [if_neg h4]
    by_cases h5 : j ≤ 10000000
    · rw [if_pos h5]
      have hlog : 10 * (29 / 40 : ℝ) ≤ Real.log ((10 ^ 7 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
      have hjgt : (((Finset.Icc 1 (10 ^ 7)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (j : ℝ) := by
        have : (1000001 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1000001 ≤ j)
        linarith only [hpi7_lt, this]
      exact asymp_rank_inv_le_clean R4 (10 ^ 7) (29 / 40) (by norm_num) hlog
        (pi60_4_le_10_pow_7 R4 hR4 hR4_4) hjgt hrank (by dsimp [j]; omega) hq_pr.pos
    rw [if_neg h5]
    by_cases h6 : j ≤ 1000000000
    · rw [if_pos h6]
      have hlog : 10 * (139 / 200 : ℝ) ≤ Real.log ((10 ^ 8 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
      have hjgt : (((Finset.Icc 1 (10 ^ 8)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (j : ℝ) := by
        have : (10000001 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 10000001 ≤ j)
        linarith only [hpi8_lt, this]
      exact asymp_rank_inv_le_clean R4 (10 ^ 8) (139 / 200) (by norm_num) hlog
        (pi60_4_le_10_pow_8 R4 hR4 hR4_4) hjgt hrank (by dsimp [j]; omega) hq_pr.pos
    rw [if_neg h6]
    by_cases h7 : j ≤ 10000000000000
    · rw [if_pos h7]
      have hlog : 10 * (33 / 50 : ℝ) ≤ Real.log ((10 ^ 10 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
      have hjgt : (((Finset.Icc 1 (10 ^ 10)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (j : ℝ) := by
        have : (1000000001 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1000000001 ≤ j)
        linarith only [hpi10_lt, this]
      exact asymp_rank_inv_le_clean R4 (10 ^ 10) (33 / 50) (by norm_num) hlog
        (pi60_4_le_10_pow_10 R4 hR4 hR4_4) hjgt hrank (by dsimp [j]; omega) hq_pr.pos
    rw [if_neg h7]
    by_cases h8 : j ≤ 10000000000000000000
    · rw [if_pos h8]
      have hlog : 10 * (31 / 50 : ℝ) ≤ Real.log ((10 ^ 14 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
      have hjgt : (((Finset.Icc 1 (10 ^ 14)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (j : ℝ) := by
        have : (10000000000001 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 10000000000001 ≤ j)
        linarith only [hpi14_lt, this]
      exact asymp_rank_inv_le_clean R4 (10 ^ 14) (31 / 50) (by norm_num) hlog
        (pi60_4_le_10_pow_14 R4 hR4 hR4_4) hjgt hrank (by dsimp [j]; omega) hq_pr.pos
    rw [if_neg h8]
    by_cases h9 : j ≤ 1000000000000000000000000000000000000000
    · rw [if_pos h9]
      have hlog : 10 * (59 / 100 : ℝ) ≤ Real.log ((10 ^ 20 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
      have hjgt : (((Finset.Icc 1 (10 ^ 20)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (j : ℝ) := by
        have : (10000000000000000001 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 10000000000000000001 ≤ j)
        linarith only [hpi20_lt, this]
      exact asymp_rank_inv_le_clean R4 (10 ^ 20) (59 / 100) (by norm_num) hlog
        (pi60_4_le_10_pow_20 R4 hR4 hR4_4) hjgt hrank (by dsimp [j]; omega) hq_pr.pos
    rw [if_neg h9]
    have hlog : 10 * (14 / 25 : ℝ) ≤ Real.log ((10 ^ 40 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith [log_ten_gt]
    have hjgt : (((Finset.Icc 1 (10 ^ 40)).filter (fun p => p.Prime ∧ p % 60 ∈ R4)).card : ℝ) < (j : ℝ) := by
      have : (1000000000000000000000000000000000000001 : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (by omega : 1000000000000000000000000000000000000001 ≤ j)
      linarith only [hpi40_lt, this]
    exact asymp_rank_inv_le_clean R4 (10 ^ 40) (14 / 25) (by norm_num) hlog
      (pi60_4_le_10_pow_40 R4 hR4 hR4_4) hjgt hrank (by dsimp [j]; omega) hq_pr.pos
  have hsum_ub : ∑ i : Fin m, ub (308 + (i : ℕ)) ≤ ∑ j ∈ Finset.Ioc 307 X_hi, ub j := by
    have hbij : ∑ i : Fin m, ub (308 + (i : ℕ)) = ∑ j ∈ Finset.Ioc 307 (307 + m), ub j := by
      refine Finset.sum_bij (fun i _ => 308 + (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i _; rw [Finset.mem_Ioc]; omega
      · intro i1 _ i2 _ heq; ext; omega
      · intro j hj; rw [Finset.mem_Ioc] at hj
        refine ⟨⟨j - 308, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro i _; rfl
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hm) fun j hj _ => ?_
    rw [Finset.mem_Ioc] at hj
    exact hub_nn j (by omega)
  have hsub_307_800 : ∑ j ∈ Finset.Ioc 307 800, ub j = (493 : ℝ) / 10000 := by
    have hterm : ∀ j ∈ Finset.Ioc 307 800, ub j = (1 : ℝ) / 10000 := fun j hj => by
      rw [Finset.mem_Ioc] at hj; simp [ub, hj.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc]
    norm_num
  have hsub_800_10k : ∑ j ∈ Finset.Ioc 800 10000, ub j ≤ (3000000 : ℝ) / 23238330 :=
    tail_Ioc_shift_bound ub 285 800 10000 3 1 (1000000 / 23238330) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 800 := by omega
        dsimp only [ub]; rw [if_neg h1, if_pos hj.2, div_eq_mul_inv, mul_inv_rev]; ring) (by norm_num) (by norm_num)
  have hsub_10k_100k : ∑ j ∈ Finset.Ioc 10000 100000, ub j ≤ (13000000 : ℝ) / 139101675 :=
    tail_Ioc_shift_bound ub 2600 10000 100000 13 5 (1000000 / 27820335) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 800 := by omega
        have h2 : ¬ j ≤ 10000 := by omega
        dsimp only [ub]; rw [if_neg h1, if_neg h2, if_pos hj.2, div_eq_mul_inv, mul_inv_rev]; ring) (by norm_num) (by norm_num)
  have hsub_100k_1M : ∑ j ∈ Finset.Ioc 100000 1000000, ub j ≤ (23000000 : ℝ) / 290507040 :=
    tail_Ioc_shift_bound ub 23404 100000 1000000 23 9 (1000000 / 32278560) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 800 := by omega
        have h2 : ¬ j ≤ 10000 := by omega
        have h3 : ¬ j ≤ 100000 := by omega
        dsimp only [ub]; rw [if_neg h1, if_neg h2, if_neg h3, if_pos hj.2, div_eq_mul_inv, mul_inv_rev]; ring) (by norm_num) (by norm_num)
  have hsub_1M_10M : ∑ j ∈ Finset.Ioc 1000000 10000000, ub j ≤ (29 : ℝ) / 40 * (1 / 7) :=
    tail_Ioc_loglog_bound ub 1000000 10000000 7 8 (29 / 40) (1 / 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 800 := by omega
        have h2 : ¬ j ≤ 10000 := by omega
        have h3 : ¬ j ≤ 100000 := by omega
        have h4 : ¬ j ≤ 1000000 := by omega
        simp [ub, h1, h2, h3, h4, hj.2])
      (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (8 : ℝ) / 7)])
  have hsub_10M_1G : ∑ j ∈ Finset.Ioc 10000000 1000000000, ub j ≤ (139 : ℝ) / 200 * (3 / 13) :=
    tail_Ioc_loglog_bound ub 10000000 1000000000 8 10 (139 / 200) (3 / 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 800 := by omega
        have h2 : ¬ j ≤ 10000 := by omega
        have h3 : ¬ j ≤ 100000 := by omega
        have h4 : ¬ j ≤ 1000000 := by omega
        have h5 : ¬ j ≤ 10000000 := by omega
        simp [ub, h1, h2, h3, h4, h5, hj.2])
      ((log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le)
  have hsub_1G_10T : ∑ j ∈ Finset.Ioc 1000000000 10000000000000, ub j ≤ (33 : ℝ) / 50 * (5 / 14) :=
    tail_Ioc_loglog_bound ub 1000000000 10000000000000 10 14 (33 / 50) (5 / 14)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 800 := by omega
        have h2 : ¬ j ≤ 10000 := by omega
        have h3 : ¬ j ≤ 100000 := by omega
        have h4 : ¬ j ≤ 1000000 := by omega
        have h5 : ¬ j ≤ 10000000 := by omega
        have h6 : ¬ j ≤ 1000000000 := by omega
        simp [ub, h1, h2, h3, h4, h5, h6, hj.2])
      ((log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le)
  have hsub_10T_10E : ∑ j ∈ Finset.Ioc 10000000000000 10000000000000000000, ub j ≤ (31 : ℝ) / 50 * (5 / 14) :=
    tail_Ioc_loglog_bound ub 10000000000000 10000000000000000000 14 20 (31 / 50) (5 / 14)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 800 := by omega
        have h2 : ¬ j ≤ 10000 := by omega
        have h3 : ¬ j ≤ 100000 := by omega
        have h4 : ¬ j ≤ 1000000 := by omega
        have h5 : ¬ j ≤ 10000000 := by omega
        have h6 : ¬ j ≤ 1000000000 := by omega
        have h7 : ¬ j ≤ 10000000000000 := by omega
        simp [ub, h1, h2, h3, h4, h5, h6, h7, hj.2])
      ((log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le)
  have hsub_10E_39 : ∑ j ∈ Finset.Ioc 10000000000000000000 1000000000000000000000000000000000000000, ub j ≤
      (59 : ℝ) / 100 * (16 / 23) :=
    tail_Ioc_loglog_bound ub 10000000000000000000 1000000000000000000000000000000000000000 20 40 (59 / 100) (16 / 23)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 800 := by omega
        have h2 : ¬ j ≤ 10000 := by omega
        have h3 : ¬ j ≤ 100000 := by omega
        have h4 : ¬ j ≤ 1000000 := by omega
        have h5 : ¬ j ≤ 10000000 := by omega
        have h6 : ¬ j ≤ 1000000000 := by omega
        have h7 : ¬ j ≤ 10000000000000 := by omega
        have h8 : ¬ j ≤ 10000000000000000000 := by omega
        simp [ub, h1, h2, h3, h4, h5, h6, h7, h8, hj.2])
      ((log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)).le)
  have hsub_39_Xhi : ∑ j ∈ Finset.Ioc 1000000000000000000000000000000000000000 X_hi, ub j ≤
      (14 / 25 : ℝ) * tail_log_hi :=
    tail_Ioc_top_bound_40 ub X_hi E (14 / 25) tail_log_hi hE hXhi_ge hXhi_le (by norm_num) (fun j hj => by
      rw [Finset.mem_Ioc] at hj
      have h1 : ¬ j ≤ 800 := by omega
      have h2 : ¬ j ≤ 10000 := by omega
      have h3 : ¬ j ≤ 100000 := by omega
      have h4 : ¬ j ≤ 1000000 := by omega
      have h5 : ¬ j ≤ 10000000 := by omega
      have h6 : ¬ j ≤ 1000000000 := by omega
      have h7 : ¬ j ≤ 10000000000000 := by omega
      have h8 : ¬ j ≤ 10000000000000000000 := by omega
      have h9 : ¬ j ≤ 1000000000000000000000000000000000000000 := by omega
      simp [ub, h1, h2, h3, h4, h5, h6, h7, h8, h9]) htail_log
  have hcomb : ∑ j ∈ Finset.Ioc 307 X_hi, ub j ≤ (1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * tail_log_hi := by
    rw [sum_Ioc_split (by norm_num : 307 ≤ 800) (by omega : 800 ≤ X_hi)]
    rw [sum_Ioc_split (by norm_num : 800 ≤ 10000) (by omega : 10000 ≤ X_hi)]
    rw [sum_Ioc_split (by norm_num : 10000 ≤ 100000) (by omega : 100000 ≤ X_hi)]
    rw [sum_Ioc_split (by norm_num : 100000 ≤ 1000000) (by omega : 1000000 ≤ X_hi)]
    rw [sum_Ioc_split (by norm_num : 1000000 ≤ 10000000) (by omega : 10000000 ≤ X_hi)]
    rw [sum_Ioc_split (by norm_num : 10000000 ≤ 1000000000) (by omega : 1000000000 ≤ X_hi)]
    rw [sum_Ioc_split (by norm_num : 1000000000 ≤ 10000000000000) (by omega : 10000000000000 ≤ X_hi)]
    rw [sum_Ioc_split (by norm_num : 10000000000000 ≤ 10000000000000000000) (by omega : 10000000000000000000 ≤ X_hi)]
    rw [sum_Ioc_split (by norm_num : 10000000000000000000 ≤ 1000000000000000000000000000000000000000) hXhi_ge]
    have hnum_sum : (493 : ℝ) / 10000 + 3000000 / 23238330 + 13000000 / 139101675 +
        23000000 / 290507040 + (29 / 40) * (1 / 7) + (139 / 200) * (3 / 13) +
        (33 / 50) * (5 / 14) + (31 / 50) * (5 / 14) + (59 / 100) * (16 / 23) ≤
        1482560 / 1000000 := by norm_num
    linarith only [hsub_307_800, hsub_800_10k, hsub_10k_100k, hsub_100k_1M, hsub_1M_10M,
      hsub_10M_1G, hsub_1G_10T, hsub_10T_10E, hsub_10E_39, hsub_39_Xhi, hnum_sum]
  calc ∑ p ∈ P_gt, (1 / (p : ℝ)) = ∑ i : Fin m, (1 / ((q i : ℕ) : ℝ)) := hsum_eq
    _ ≤ ∑ i : Fin m, ub (308 + (i : ℕ)) := Finset.sum_le_sum fun i _ => hterm_le i
    _ ≤ ∑ j ∈ Finset.Ioc 307 X_hi, ub j := hsum_ub
    _ ≤ (1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * tail_log_hi := hcomb


private lemma pow_le_pow_var (a b c : ℕ) (ha : 0 < a) (hbc : b ≤ c) : a ^ b ≤ a ^ c :=
  Nat.pow_le_pow_right ha hbc

private lemma le_mul_1001_pow_var (a E Em3 : ℕ) (ha : a ≤ 10 ^ 39)
    (hsub : E - 3 = Em3) (h39 : 39 ≤ Em3) :
    a ≤ 1001 * 10 ^ (E - 3) := by
  rw [hsub]
  have h1 : 10 ^ 39 ≤ 10 ^ Em3 := Nat.pow_le_pow_right (by decide) h39
  have h2 : 10 ^ Em3 ≤ 1001 * 10 ^ Em3 := by omega
  exact ha.trans (h1.trans h2)

private lemma add_le_1001_pow_var (c x E Em3 : ℕ) (hc : c ≤ 10 ^ 3)
    (hx : x < 10 ^ E) (hE : E = 3 + Em3) (hsub : E - 3 = Em3) (h3 : 3 ≤ Em3) :
    c + x ≤ 1001 * 10 ^ (E - 3) := by
  have h1 : c ≤ 10 ^ Em3 := hc.trans (Nat.pow_le_pow_right (by decide) h3)
  have hm3 : 1001 * 10 ^ (E - 3) = 10 ^ Em3 + 10 ^ E := by
    rw [hsub, hE, pow_add]; ring
  rw [hm3]
  exact Nat.add_le_add h1 hx.le




private lemma prime_mod60_R4_11_of_mod12 {p : ℕ} (hp : p.Prime) (h12 : p % 12 = 11) :
    p % 60 ∈ ({11, 23, 47, 59} : Finset ℕ) := by
  have h5 : p % 5 ≠ 0 := fun h0 => by
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have h60 : p % 60 < 60 := Nat.mod_lt p (by decide)
  have h12' : (p % 60) % 12 = 11 := by omega
  have h5' : (p % 60) % 5 ≠ 0 := by omega
  generalize p % 60 = r at h60 h12' h5' ⊢
  interval_cases r <;> first | omega | decide

private lemma prime_mod60_R4_7_of_mod12 {p : ℕ} (hp : p.Prime) (h12 : p % 12 = 7) :
    p % 60 ∈ ({7, 19, 31, 43} : Finset ℕ) := by
  have h5 : p % 5 ≠ 0 := fun h0 => by
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have h60 : p % 60 < 60 := Nat.mod_lt p (by decide)
  have h12' : (p % 60) % 12 = 7 := by omega
  have h5' : (p % 60) % 5 ≠ 0 := by omega
  generalize p % 60 = r at h60 h12' h5' ⊢
  interval_cases r <;> first | omega | decide

private lemma sum_real_gt_k {n k : ℕ} (hn0 : n ≠ 0)
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    (k : ℝ) < ∑ p ∈ n.primeFactors, (1 / (p : ℝ)) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hinv_pos : (0 : ℚ) < 1 / (n : ℚ) := one_div_pos.mpr hn_pos
  have hq_gt : (k : ℚ) < ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) := by linarith
  have hr_gt : ((k : ℚ) : ℝ) < ((∑ p ∈ n.primeFactors, (1 / (p : ℚ)) : ℚ) : ℝ) := by
    exact_mod_cast hq_gt
  simpa using hr_gt

private lemma card_ge_R4_11_gen (E Em3 k p q : ℕ)
    (hE42 : 42 ≤ E) (hEm3 : E - 3 = Em3) (hq : 0 < q)
    (hpow : ((((E + 1 : ℕ) : ℝ) / 40 + 1 / 92000 : ℝ)) ^ q < (2.718 : ℝ) ^ p)
    (hsum_lt : (368796 : ℝ) / 1000000 + (1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * ((p : ℝ) / (q : ℝ)) < (k : ℝ))
    {n : ℕ} (hn0 : n ≠ 0)
    (hpf12 : ∀ r ∈ n.primeFactors, r % 12 = 11)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    10 ^ E ≤ n.primeFactors.card := by
  by_contra hlt
  have hcard_lt : n.primeFactors.card < 10 ^ E := lt_of_not_ge hlt
  let R4 : Finset ℕ := {11, 23, 47, 59}
  let P_sm := n.primeFactors.filter (fun r => r ≤ 10000)
  let P_gt := n.primeFactors.filter (fun r => 10000 < r)
  have hdisj : Disjoint P_sm P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : P_sm ∪ P_gt = n.primeFactors := by
    ext r; simp only [P_sm, P_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hle : r ≤ 10000
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
  have hsm_le : ∑ r ∈ P_sm, (1 / (r : ℝ)) ≤ (368796 : ℝ) / 1000000 :=
    p60_4_11_10000_data.2 P_sm fun r hr => by
      simp only [P_sm, Finset.mem_filter] at hr
      have hpr := Nat.prime_of_mem_primeFactors hr.1
      exact ⟨hpr, hr.2, prime_mod60_R4_11_of_mod12 hpr (hpf12 r hr.1)⟩
  have hgt_card : 307 + P_gt.card ≤ 1001 * 10 ^ (E - 3) := by
    have hle_n : P_gt.card < 10 ^ E :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hcard_lt
    exact add_le_1001_pow_var 307 P_gt.card E Em3 (by decide) hle_n (by omega) hEm3 (by omega)
  have hX_ge : 1000000000000000000000000000000000000000 ≤ 1001 * 10 ^ (E - 3) :=
    le_mul_1001_pow_var 1000000000000000000000000000000000000000 E Em3 (by norm_num) hEm3 (by omega)
  have hlog : Real.log (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) - Real.log (40 * Real.log 10) ≤
      (p : ℝ) / (q : ℝ) :=
    tail_log_bound_of_pow_40 E p q hq hpow
  have hgt_le : ∑ r ∈ P_gt, (1 / (r : ℝ)) ≤ (1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * ((p : ℝ) / (q : ℝ)) :=
    selberg_tail_sum_4_le R4 (by decide) (by decide) p60_4_11_10000_data.1 (1001 * 10 ^ (E - 3)) E (by omega) hX_ge
      (le_refl _)
      (fun r hr => by
        simp only [P_gt, Finset.mem_filter] at hr
        have hpr := Nat.prime_of_mem_primeFactors hr.1
        exact ⟨hpr, hr.2, prime_mod60_R4_11_of_mod12 hpr (hpf12 r hr.1)⟩)
      hgt_card hlog
  have htot_eq : ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) =
      ∑ r ∈ P_sm, (1 / (r : ℝ)) + ∑ r ∈ P_gt, (1 / (r : ℝ)) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hgt_k := sum_real_gt_k hn0 hsum
  linarith only [hgt_k, htot_eq, hsm_le, hgt_le, hsum_lt]

private lemma card_ge_R8_gen (E Em3 k p q : ℕ)
    (hE42 : 42 ≤ E) (hEm3 : E - 3 = Em3) (hq : 0 < q)
    (hpow : ((((E + 1 : ℕ) : ℝ) / 40 + 1 / 92000 : ℝ)) ^ q < (2.718 : ℝ) ^ p)
    (hsum_lt : (368796 : ℝ) / 1000000 + (456551 : ℝ) / 1000000 +
      2 * ((1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * ((p : ℝ) / (q : ℝ))) < (k : ℝ))
    {n : ℕ} (hn0 : n ≠ 0) (hn3 : ¬ (3 ∣ n))
    (hpf : ∀ r ∈ n.primeFactors, 7 ≤ r ∧ r % 4 = 3)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    10 ^ E ≤ n.primeFactors.card := by
  by_contra hlt
  have hcard_lt : n.primeFactors.card < 10 ^ E := lt_of_not_ge hlt
  let R11 : Finset ℕ := {11, 23, 47, 59}
  let R7 : Finset ℕ := {7, 19, 31, 43}
  let P11 := n.primeFactors.filter (fun r => r % 12 = 11)
  let P7 := n.primeFactors.filter (fun r => r % 12 = 7)
  have hdisj12 : Disjoint P11 P7 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion12 : P11 ∪ P7 = n.primeFactors := by
    ext r; simp only [P11, P7, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hpr := Nat.prime_of_mem_primeFactors h
      have hdvd := Nat.dvd_of_mem_primeFactors h
      have hne3 : r ≠ 3 := fun h3 => hn3 (h3 ▸ hdvd)
      have h3nd : ¬ (3 ∣ r) := fun h3 => hne3 ((hpr.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm
      have h4 := (hpf r h).2
      have h12 : r % 12 = 11 ∨ r % 12 = 7 := by omega
      rcases h12 with h12 | h12
      · exact Or.inl ⟨h, h12⟩
      · exact Or.inr ⟨h, h12⟩
  have hX_ge : 1000000000000000000000000000000000000000 ≤ 1001 * 10 ^ (E - 3) :=
    le_mul_1001_pow_var 1000000000000000000000000000000000000000 E Em3 (by norm_num) hEm3 (by omega)
  have hlog : Real.log (((E + 1 : ℕ) : ℝ) * Real.log 10 + 1 / 1000) - Real.log (40 * Real.log 10) ≤
      (p : ℝ) / (q : ℝ) :=
    tail_log_bound_of_pow_40 E p q hq hpow
  have hsum_P11 : ∑ r ∈ P11, (1 / (r : ℝ)) ≤
      (368796 : ℝ) / 1000000 + ((1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * ((p : ℝ) / (q : ℝ))) := by
    let P_sm := P11.filter (fun r => r ≤ 10000)
    let P_gt := P11.filter (fun r => 10000 < r)
    have hdisj : Disjoint P_sm P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : P_sm ∪ P_gt = P11 := by
      ext r; simp only [P_sm, P_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : r ≤ 10000
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    have hsm_le : ∑ r ∈ P_sm, (1 / (r : ℝ)) ≤ (368796 : ℝ) / 1000000 :=
      p60_4_11_10000_data.2 P_sm fun r hr => by
        simp only [P_sm, P11, Finset.mem_filter] at hr
        have hpr := Nat.prime_of_mem_primeFactors hr.1.1
        exact ⟨hpr, hr.2, prime_mod60_R4_11_of_mod12 hpr hr.1.2⟩
    have hgt_card : 307 + P_gt.card ≤ 1001 * 10 ^ (E - 3) := by
      have hle_n : P_gt.card < 10 ^ E :=
        lt_of_le_of_lt ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card (Finset.filter_subset _ _))) hcard_lt
      exact add_le_1001_pow_var 307 P_gt.card E Em3 (by decide) hle_n (by omega) hEm3 (by omega)
    have hgt_le : ∑ r ∈ P_gt, (1 / (r : ℝ)) ≤ (1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * ((p : ℝ) / (q : ℝ)) :=
      selberg_tail_sum_4_le R11 (by decide) (by decide) p60_4_11_10000_data.1 (1001 * 10 ^ (E - 3)) E (by omega) hX_ge
        (le_refl _)
        (fun r hr => by
          simp only [P_gt, P11, Finset.mem_filter] at hr
          have hpr := Nat.prime_of_mem_primeFactors hr.1.1
          exact ⟨hpr, hr.2, prime_mod60_R4_11_of_mod12 hpr hr.1.2⟩)
        hgt_card hlog
    rw [← hunion, Finset.sum_union hdisj]
    linarith only [hsm_le, hgt_le]
  have hsum_P7 : ∑ r ∈ P7, (1 / (r : ℝ)) ≤
      (456551 : ℝ) / 1000000 + ((1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * ((p : ℝ) / (q : ℝ))) := by
    let P_sm := P7.filter (fun r => r ≤ 10000)
    let P_gt := P7.filter (fun r => 10000 < r)
    have hdisj : Disjoint P_sm P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : P_sm ∪ P_gt = P7 := by
      ext r; simp only [P_sm, P_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : r ≤ 10000
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    have hsm_le : ∑ r ∈ P_sm, (1 / (r : ℝ)) ≤ (456551 : ℝ) / 1000000 :=
      p60_4_7_10000_data.2 P_sm fun r hr => by
        simp only [P_sm, P7, Finset.mem_filter] at hr
        have hpr := Nat.prime_of_mem_primeFactors hr.1.1
        exact ⟨hpr, hr.2, prime_mod60_R4_7_of_mod12 hpr hr.1.2⟩
    have hgt_card : 307 + P_gt.card ≤ 1001 * 10 ^ (E - 3) := by
      have hle_n : P_gt.card < 10 ^ E :=
        lt_of_le_of_lt ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card (Finset.filter_subset _ _))) hcard_lt
      exact add_le_1001_pow_var 307 P_gt.card E Em3 (by decide) hle_n (by omega) hEm3 (by omega)
    have hT0_ge : 307 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R7)).card :=
      le_trans (by decide) p60_4_7_10000_data.1
    have hgt_le : ∑ r ∈ P_gt, (1 / (r : ℝ)) ≤ (1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * ((p : ℝ) / (q : ℝ)) :=
      selberg_tail_sum_4_le R7 (by decide) (by decide) hT0_ge (1001 * 10 ^ (E - 3)) E (by omega) hX_ge
        (le_refl _)
        (fun r hr => by
          simp only [P_gt, P7, Finset.mem_filter] at hr
          have hpr := Nat.prime_of_mem_primeFactors hr.1.1
          exact ⟨hpr, hr.2, prime_mod60_R4_7_of_mod12 hpr hr.1.2⟩)
        hgt_card hlog
    rw [← hunion, Finset.sum_union hdisj]
    linarith only [hsm_le, hgt_le]
  have htot_eq : ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) =
      ∑ r ∈ P11, (1 / (r : ℝ)) + ∑ r ∈ P7, (1 / (r : ℝ)) := by
    rw [← hunion12, Finset.sum_union hdisj12]
  have hgt_k := sum_real_gt_k hn0 hsum
  linarith only [hgt_k, htot_eq, hsum_P11, hsum_P7, hsum_lt]



/- ## Section 4: Harmonic divisor-sum bounds and Euler-product lower bounds on `ω(L)` -/

private lemma sum_divisors_factor_split {L p k : ℕ} (hp : p.Prime) (hL0 : L ≠ 0)
    (hk : k = padicValNat p L) (hnd : ¬ p ∣ L / p ^ k) (f : ℕ → ℝ)
    (hf_mul : ∀ a b : ℕ, f (a * b) = f a * f b) :
    ∑ d ∈ L.divisors, f d =
      (∑ a ∈ Finset.range (k + 1), f (p ^ a)) * ∑ b ∈ (L / p ^ k).divisors, f b := by
  have : Fact p.Prime := ⟨hp⟩
  have hpk : p ^ k ∣ L := hk ▸ pow_padicValNat_dvd
  set M := L / p ^ k
  have hM0 : M ≠ 0 := fun h => hL0 (by
    have := Nat.mul_div_cancel' hpk
    rw [show L / p ^ k = M from rfl, h, mul_zero] at this
    exact this.symm)
  have hL_eq : p ^ k * M = L := Nat.mul_div_cancel' hpk
  have padic_pow_mul : ∀ a b : ℕ, b ≠ 0 → ¬ p ∣ b → padicValNat p (p ^ a * b) = a := by
    intro a b hb0 hnb
    have hcop : ∀ c : ℕ, Nat.Coprime (p ^ c) b := fun c =>
      (hp.coprime_iff_not_dvd.mpr hnb).pow_left c
    have hle : padicValNat p (p ^ a * b) ≤ a := by
      have hdvd : p ^ padicValNat p (p ^ a * b) ∣ p ^ a * b := pow_padicValNat_dvd
      have hda : p ^ padicValNat p (p ^ a * b) ∣ p ^ a :=
        (hcop _).dvd_of_dvd_mul_right hdvd
      have hpow_le : p ^ padicValNat p (p ^ a * b) ≤ p ^ a := Nat.le_of_dvd (pow_pos hp.pos a) hda
      by_contra hlt
      have hgt : a < padicValNat p (p ^ a * b) := Nat.lt_of_not_le hlt
      have : p ^ a < p ^ padicValNat p (p ^ a * b) := Nat.pow_lt_pow_right hp.one_lt hgt
      omega
    have hge : a ≤ padicValNat p (p ^ a * b) :=
      (padicValNat_dvd_iff_le (mul_ne_zero (pow_ne_zero a hp.ne_zero) hb0)).mp (dvd_mul_right _ _)
    exact le_antisymm hle hge
  have hdiv_eq : L.divisors = (Finset.range (k + 1) ×ˢ M.divisors).image (fun x => p ^ x.1 * x.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hdL, _⟩
      have hd0 : d ≠ 0 := fun h => hL0 (zero_dvd_iff.mp (h ▸ hdL))
      let a := padicValNat p d
      have hpa : p ^ a ∣ d := pow_padicValNat_dvd
      let b := d / p ^ a
      have hb0 : b ≠ 0 := fun h => hd0 (by
        have := Nat.mul_div_cancel' hpa
        rw [show d / p ^ a = b from rfl, h, mul_zero] at this
        exact this.symm)
      have hnb : ¬ p ∣ b := fun hpb => by
        have hpa1 : p ^ (a + 1) ∣ d := by
          have := mul_dvd_mul_left (p ^ a) hpb
          rwa [Nat.mul_div_cancel' hpa, ← pow_succ] at this
        have : a + 1 ≤ a := (padicValNat_dvd_iff_le hd0).mp hpa1
        omega
      have ha_le : a ≤ k := by
        have hpaL : p ^ a ∣ p ^ k * M := hL_eq ▸ (hpa.trans hdL)
        have hpa_pk : p ^ a ∣ p ^ k := (hp.coprime_iff_not_dvd.mpr hnd).pow_left a |>.dvd_of_dvd_mul_right hpaL
        have hpow_le : p ^ a ≤ p ^ k := Nat.le_of_dvd (pow_pos hp.pos k) hpa_pk
        by_contra hlt
        have hgt : k < a := Nat.lt_of_not_le hlt
        have : p ^ k < p ^ a := Nat.pow_lt_pow_right hp.one_lt hgt
        omega
      have hbM : b ∣ M := by
        have hbm : b ∣ p ^ k * M := hL_eq ▸ ((Nat.div_dvd_of_dvd hpa).trans hdL)
        have hcop_b : Nat.Coprime b (p ^ k) := (hp.coprime_iff_not_dvd.mpr hnb).symm.pow_right k
        exact hcop_b.dvd_of_dvd_mul_left hbm
      refine ⟨(a, b), ⟨Nat.lt_succ_of_le ha_le, hbM, hM0⟩, Nat.mul_div_cancel' hpa⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hbM, _⟩, rfl⟩
      refine ⟨?_, hL0⟩
      rw [← hL_eq]
      exact mul_dvd_mul (pow_dvd_pow p (Nat.lt_succ_iff.mp ha)) hbM
  have hinj : ∀ x ∈ (Finset.range (k + 1) ×ˢ M.divisors),
      ∀ y ∈ (Finset.range (k + 1) ×ˢ M.divisors),
      p ^ x.1 * x.2 = p ^ y.1 * y.2 → x = y := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    rw [Finset.mem_product, Nat.mem_divisors] at h1 h2
    have hb1_0 : b1 ≠ 0 := fun h => hM0 (zero_dvd_iff.mp (h ▸ h1.2.1))
    have hb2_0 : b2 ≠ 0 := fun h => hM0 (zero_dvd_iff.mp (h ▸ h2.2.1))
    have hnb1 : ¬ p ∣ b1 := fun hd => hnd (hd.trans h1.2.1)
    have hnb2 : ¬ p ∣ b2 := fun hd => hnd (hd.trans h2.2.1)
    have ha_eq : a1 = a2 := by
      calc a1 = padicValNat p (p ^ a1 * b1) := (padic_pow_mul a1 b1 hb1_0 hnb1).symm
        _ = padicValNat p (p ^ a2 * b2) := by rw [heq]
        _ = a2 := padic_pow_mul a2 b2 hb2_0 hnb2
    rw [ha_eq] at heq
    have hb_eq : b1 = b2 := mul_left_cancel₀ (pow_ne_zero a2 hp.ne_zero) heq
    exact Prod.ext ha_eq hb_eq
  rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product]
  simp_rw [hf_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_divisors_inv_le_prod_primeFactors (L : ℕ) (hL0 : L ≠ 0) :
    ∑ d ∈ L.divisors, (1 / (d : ℝ)) ≤
      ∏ p ∈ L.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases hL1 : L = 1
    · subst hL1; simp
    · have hL_gt : 1 < L := by omega
      obtain ⟨p, hp, hpL⟩ := Nat.exists_prime_and_dvd hL_gt.ne'
      have : Fact p.Prime := ⟨hp⟩
      let k := padicValNat p L
      let M := L / p ^ k
      have hk_pos : 1 ≤ k := one_le_padicValNat_of_dvd hL0 hpL
      have hpk : p ^ k ∣ L := pow_padicValNat_dvd
      have hM0 : M ≠ 0 := fun h => hL0 (by
        have := Nat.mul_div_cancel' hpk
        rw [show L / p ^ k = M from rfl, h, mul_zero] at this
        exact this.symm)
      have hnd : ¬ p ∣ M := fun hpm => by
        have hpk1 : p ^ (k + 1) ∣ L := by
          have := mul_dvd_mul_left (p ^ k) hpm
          rwa [Nat.mul_div_cancel' hpk, ← pow_succ] at this
        have : k + 1 ≤ k := (padicValNat_dvd_iff_le hL0).mp hpk1
        omega
      have hM_lt : M < L := Nat.div_lt_self (Nat.pos_of_ne_zero hL0) (Nat.one_lt_pow (Nat.ne_of_gt hk_pos) hp.one_lt)
      have hf_mul : ∀ a b : ℕ, (1 / ((a * b : ℕ) : ℝ)) = (1 / (a : ℝ)) * (1 / (b : ℝ)) := fun a b => by
        rw [Nat.cast_mul]; ring
      have hsplit := sum_divisors_factor_split hp hL0 rfl hnd (fun d => 1 / (d : ℝ)) hf_mul
      have hgeom : ∑ a ∈ Finset.range (k + 1), (1 / ((p ^ a : ℕ) : ℝ)) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hr_lt : (1 / (p : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hp1
        have h1r : 0 < 1 - (1 / (p : ℝ)) := sub_pos.mpr hr_lt
        have hsum_cast : ∑ a ∈ Finset.range (k + 1), (1 / ((p ^ a : ℕ) : ℝ)) =
            ∑ a ∈ Finset.range (k + 1), (1 / (p : ℝ)) ^ a := by
          refine Finset.sum_congr rfl fun a _ => by rw [Nat.cast_pow, one_div_pow]
        rw [hsum_cast, geom_sum_eq hr_lt.ne]
        have hnn : 0 ≤ (1 / (p : ℝ)) ^ (k + 1) := by positivity
        have hnum : (1 / (p : ℝ)) ^ (k + 1) - 1 ≥ -1 := by linarith
        have hsub : 1 - (1 / (p : ℝ)) ^ (k + 1) ≤ 1 := by linarith
        have hdiv : ((1 / (p : ℝ)) ^ (k + 1) - 1) / (1 / (p : ℝ) - 1) =
            (1 - (1 / (p : ℝ)) ^ (k + 1)) / (1 - 1 / (p : ℝ)) := by
          rw [← neg_div_neg_eq]; ring
        rw [hdiv]
        calc (1 - (1 / (p : ℝ)) ^ (k + 1)) / (1 - 1 / (p : ℝ))
            ≤ 1 / (1 - 1 / (p : ℝ)) := div_le_div_of_nonneg_right hsub h1r.le
          _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp [hp1.ne']
      have hih := ih M hM_lt hM0
      have hpf_eq : L.primeFactors = insert p M.primeFactors := by
        have hL_eq : p ^ k * M = L := Nat.mul_div_cancel' hpk
        rw [← hL_eq, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hM0,
          Nat.primeFactors_pow p (Nat.ne_of_gt hk_pos), hp.primeFactors, Finset.singleton_union]
      have hp_not_M : p ∉ M.primeFactors := fun hm => hnd (Nat.dvd_of_mem_primeFactors hm)
      have hM_nn : 0 ≤ ∑ b ∈ M.divisors, (1 / (b : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
      have hp_pos : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        positivity
      rw [hsplit, hpf_eq, Finset.prod_insert hp_not_M]
      exact mul_le_mul hgeom hih hM_nn hp_pos

private lemma prod_5_97_data :
    ∏ p ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ),
      ((p : ℝ) / ((p : ℝ) - 1)) ≤ (2770453 : ℝ) / 1000000 ∧
    ∏ p ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ),
      ((p : ℝ) / ((p : ℝ) - 1)) ≤ (2216363 : ℝ) / 1000000 := by
  let P5 : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  let P7 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  have h5_dec : (∏ p ∈ P5, p) * 1000000 ≤ 2770453 * (∏ p ∈ P5, (p - 1)) := by decide +kernel
  have h7_dec : (∏ p ∈ P7, p) * 1000000 ≤ 2216363 * (∏ p ∈ P7, (p - 1)) := by decide +kernel
  have h5_pos_nat : 0 < ∏ p ∈ P5, (p - 1) := by decide
  have h7_pos_nat : 0 < ∏ p ∈ P7, (p - 1) := by decide
  have hP5_2 : ∀ x ∈ P5, 2 ≤ x := by decide
  have hP7_2 : ∀ x ∈ P7, 2 ≤ x := by decide
  have h5_eq : ∏ p ∈ P5, ((p : ℝ) / ((p : ℝ) - 1)) =
      ((∏ p ∈ P5, p : ℕ) : ℝ) / ((∏ p ∈ P5, (p - 1) : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := hP5_2 p hp
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have h7_eq : ∏ p ∈ P7, ((p : ℝ) / ((p : ℝ) - 1)) =
      ((∏ p ∈ P7, p : ℕ) : ℝ) / ((∏ p ∈ P7, (p - 1) : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := hP7_2 p hp
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  constructor
  · rw [h5_eq, div_le_div_iff₀ (Nat.cast_pos.mpr h5_pos_nat) (by norm_num)]
    exact_mod_cast h5_dec
  · rw [h7_eq, div_le_div_iff₀ (Nat.cast_pos.mpr h7_pos_nat) (by norm_num)]
    exact_mod_cast h7_dec

private lemma exp_rat_lt (p q : ℕ) (B : ℝ) (hq : 0 < q) (hB : 0 < B)
    (hpow : (2.7182818286 : ℝ) ^ p < B ^ q) :
    Real.exp ((p : ℝ) / (q : ℝ)) < B := by
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : Real.exp ((p : ℝ) / (q : ℝ)) ^ q = Real.exp 1 ^ p := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    field_simp [hqR.ne']
  have h2 : Real.exp 1 ^ p < B ^ q := by
    by_cases hp : p = 0
    · subst hp; simp at hpow ⊢; exact hpow
    · exact (pow_lt_pow_left₀ he (Real.exp_pos 1).le hp).trans hpow
  exact lt_of_pow_lt_pow_left₀ q hB.le (h1.trans_lt h2)

private lemma prod_le_superset_of_one_le {f : ℕ → ℝ} {A B : Finset ℕ}
    (hsub : A ⊆ B) (h1 : ∀ x ∈ B, 1 ≤ f x) :
    ∏ x ∈ A, f x ≤ ∏ x ∈ B, f x := by
  rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
  have hA_nn : 0 ≤ ∏ x ∈ A, f x := Finset.prod_nonneg fun x hx => by linarith [h1 x (hsub hx)]
  have hrest : 1 ≤ ∏ x ∈ B \ A, f x := by
    have hgen : ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ f x) → 1 ≤ ∏ x ∈ S, f x := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s has ih =>
        intro hmem
        rw [Finset.prod_insert has]
        exact one_le_mul_of_one_le_of_one_le (hmem a (Finset.mem_insert_self a s))
          (ih fun x hx => hmem x (Finset.mem_insert_of_mem hx))
    exact hgen (B \ A) fun x hx => h1 x (Finset.sdiff_subset hx)
  exact le_mul_of_one_le_left hA_nn hrest

private lemma geom_sum_mul_sub (t : ℝ) (k : ℕ) :
    (∑ a ∈ Finset.range (k + 1), t ^ a) * (1 - t) = 1 - t ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private lemma chi3_sum_divisors_pos (L : ℕ) (hL0 : L ≠ 0) (hn3 : ¬ (3 ∣ L)) :
    0 < ∑ d ∈ L.divisors, (if d % 3 = 1 then (1 : ℝ) else if d % 3 = 2 then -1 else 0) / (d : ℝ) := by
  let chi3 : ℕ → ℝ := fun n => if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
  have chi3_mul : ∀ a b : ℕ, chi3 (a * b) = chi3 a * chi3 b := fun a b => by
    dsimp only [chi3]
    rw [Nat.mul_mod]
    have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
    interval_cases ha' : a % 3 <;> interval_cases hb' : b % 3 <;> norm_num
  have hchi3_pow : ∀ a p : ℕ, chi3 (p ^ a) = (chi3 p) ^ a := fun a p => by
    induction a with
    | zero => simp [chi3]
    | succ a ih => rw [pow_succ, pow_succ, chi3_mul, ih]
  change 0 < ∑ d ∈ L.divisors, chi3 d / (d : ℝ)
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases hL1 : L = 1
    · subst hL1; simp [chi3]
    · have hL_gt : 1 < L := by omega
      obtain ⟨p, hp, hpL⟩ := Nat.exists_prime_and_dvd hL_gt.ne'
      have hp_ne3 : p ≠ 3 := fun h => hn3 (h ▸ hpL)
      have : Fact p.Prime := ⟨hp⟩
      let k := padicValNat p L
      let M := L / p ^ k
      have hk_pos : 1 ≤ k := one_le_padicValNat_of_dvd hL0 hpL
      have hpk : p ^ k ∣ L := pow_padicValNat_dvd
      have hM0 : M ≠ 0 := fun h => hL0 (by
        have := Nat.mul_div_cancel' hpk
        rw [show L / p ^ k = M from rfl, h, mul_zero] at this
        exact this.symm)
      have hnd : ¬ p ∣ M := fun hpm => by
        have hpk1 : p ^ (k + 1) ∣ L := by
          have := mul_dvd_mul_left (p ^ k) hpm
          rwa [Nat.mul_div_cancel' hpk, ← pow_succ] at this
        have : k + 1 ≤ k := (padicValNat_dvd_iff_le hL0).mp hpk1
        omega
      have hn3_M : ¬ (3 ∣ M) := fun h3M => hn3 (h3M.trans (Nat.div_dvd_of_dvd hpk))
      have hM_lt : M < L := Nat.div_lt_self (Nat.pos_of_ne_zero hL0) (Nat.one_lt_pow (Nat.ne_of_gt hk_pos) hp.one_lt)
      have hf_mul : ∀ a b : ℕ, (chi3 (a * b) / ((a * b : ℕ) : ℝ)) =
          (chi3 a / (a : ℝ)) * (chi3 b / (b : ℝ)) := fun a b => by
        rw [chi3_mul, Nat.cast_mul]; ring
      have hsplit := sum_divisors_factor_split hp hL0 rfl hnd (fun d => chi3 d / (d : ℝ)) hf_mul
      have hp3_mod : p % 3 = 1 ∨ p % 3 = 2 := by
        have h3m : p % 3 ≠ 0 := fun h0 => hp_ne3 ((Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.dvd_of_mod_eq_zero h0))
        omega
      let t : ℝ := chi3 p / (p : ℝ)
      have ht_bounds : -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        rcases hp3_mod with h1 | h2
        · have hchi : chi3 p = 1 := by simp [chi3, h1]
          dsimp [t]; rw [hchi]
          constructor
          · linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity]
          · exact one_div_le_one_div_of_le (by norm_num) hp2
        · have hchi : chi3 p = -1 := by simp [chi3, h2]
          dsimp [t]; rw [hchi]
          have hneg : (-1 : ℝ) / (p : ℝ) = -(1 / (p : ℝ)) := by ring
          constructor
          · have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
            linarith [hneg]
          · have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
            linarith [hneg]
      have hsum_cast : ∑ a ∈ Finset.range (k + 1), chi3 (p ^ a) / ((p ^ a : ℕ) : ℝ) =
          ∑ a ∈ Finset.range (k + 1), t ^ a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hchi3_pow, Nat.cast_pow, div_pow]
      have hpow_lt : t ^ (k + 1) < 1 := by
        have habs : |t| ≤ 1 / 2 := abs_le.mpr ht_bounds
        have hp1 : |t| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg t) habs (k + 1)
        have hp2 : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
        have hlt1 : t ^ (k + 1) ≤ |t| ^ (k + 1) := by
          rw [← abs_pow]; exact le_abs_self _
        linarith
      have hfactor_pos : 0 < ∑ a ∈ Finset.range (k + 1), t ^ a := by
        have hmul := geom_sum_mul_sub t k
        have h1t : 0 < 1 - t := by linarith [ht_bounds.2]
        have hnum : 0 < 1 - t ^ (k + 1) := by linarith
        nlinarith only [hmul, h1t, hnum]
      rw [hsplit, hsum_cast]
      exact mul_pos hfactor_pos (ih M hM_lt hM0 hn3_M)


private lemma L_sum_divisors_ge_three_k {n m p q L k : ℕ}
    (hn0 : n ≠ 0) (hn3 : ¬ (3 ∣ n)) (hL0 : L ≠ 0)
    (hp_mem : p ∈ n.primeFactors) (hq_mem : q ∈ n.primeFactors) (hpq : p < q)
    (hpf_eq : m.primeFactors = (n.primeFactors.erase q).erase p)
    (hpf : ∀ r ∈ n.primeFactors, 7 ≤ r ∧ r % 4 = 3)
    (hL_def : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    3 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
  suffices hR : 3 * ((k : ℝ) - 1 / (p : ℝ) - 1 / (q : ℝ)) < ∑ d ∈ L.divisors, (1 / (d : ℝ)) by
    have hcast : ((3 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) : ℚ) : ℝ) <
        ((∑ d ∈ L.divisors, (1 / (d : ℚ)) : ℚ) : ℝ) := by
      push_cast; exact hR
    exact Rat.cast_lt.mp hcast
  have hsum_gt : (k : ℝ) < ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) := sum_real_gt_k hn0 hsum
  have hsplit : ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) =
      1 / (q : ℝ) + 1 / (p : ℝ) + ∑ r ∈ m.primeFactors, (1 / (r : ℝ)) := by
    rw [hpf_eq]
    have hq_erase := Finset.add_sum_erase n.primeFactors (fun r => (1 / (r : ℝ))) hq_mem
    have hp_in_er : p ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨by omega, hp_mem⟩
    have hp_erase := Finset.add_sum_erase (n.primeFactors.erase q) (fun r => (1 / (r : ℝ))) hp_in_er
    linarith
  have hm_sum_gt : (k : ℝ) - 1 / (p : ℝ) - 1 / (q : ℝ) < ∑ r ∈ m.primeFactors, (1 / (r : ℝ)) := by
    linarith
  let D_ne1 := L.divisors.filter (fun d => d % 3 ≠ 1)
  have hmap_le : ∑ r ∈ m.primeFactors, (1 / (r : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ d ∈ D_ne1, (1 / (d : ℝ)) := by
    have hterm_le : ∀ r ∈ m.primeFactors, (1 / (r : ℝ)) ≤ (1 / 2 : ℝ) * (1 / (((r - 1) / 2 : ℕ) : ℝ)) := fun r hr => by
      have hr_n : r ∈ n.primeFactors := by
        rw [hpf_eq] at hr
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
      have ⟨hr7, hr4⟩ := hpf r hr_n
      have hd_pos : (0 : ℝ) < (((r - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (r - 1) / 2)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hr_eq : (r : ℝ) = 2 * (((r - 1) / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : r = 2 * ((r - 1) / 2) + 1)
      rw [one_div_mul_one_div, div_le_div_iff₀ hr_pos (by positivity)]
      linarith
    have hsum1 : ∑ r ∈ m.primeFactors, (1 / (r : ℝ)) ≤
        (1 / 2 : ℝ) * ∑ r ∈ m.primeFactors, (1 / (((r - 1) / 2 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hinj : Set.InjOn (fun r : ℕ => ((r - 1) / 2 : ℕ)) (m.primeFactors : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      dsimp only at heq
      have hr1_n : r1 ∈ n.primeFactors := by
        rw [hpf_eq] at hr1; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr1)
      have hr2_n : r2 ∈ n.primeFactors := by
        rw [hpf_eq] at hr2; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr2)
      have h1 := (hpf r1 hr1_n).2
      have h2 := (hpf r2 hr2_n).2
      omega
    have himg_sub : m.primeFactors.image (fun r : ℕ => ((r - 1) / 2 : ℕ)) ⊆ D_ne1 := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
      have hr_n : r ∈ n.primeFactors := by
        rw [hpf_eq] at hr; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
      have hpr := Nat.prime_of_mem_primeFactors hr_n
      have hdvd_n := Nat.dvd_of_mem_primeFactors hr_n
      have hne3 : r ≠ 3 := fun h3 => hn3 (h3 ▸ hdvd_n)
      have h3nd : ¬ (3 ∣ r) := fun h3 => hne3 ((hpr.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm
      have ⟨hr7, hr4⟩ := hpf r hr_n
      have hd_dvd : (r - 1) / 2 ∣ L := by rw [hL_def]; exact Finset.dvd_lcm hr
      simp only [D_ne1, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hd_dvd, hL0⟩, by omega⟩
    have hsum_img : ∑ d ∈ m.primeFactors.image (fun r : ℕ => ((r - 1) / 2 : ℕ)), (1 / ((d : ℕ) : ℝ)) =
        ∑ r ∈ m.primeFactors, (1 / (((r - 1) / 2 : ℕ) : ℝ)) :=
      Finset.sum_image hinj
    have hsum2 : ∑ r ∈ m.primeFactors, (1 / (((r - 1) / 2 : ℕ) : ℝ)) ≤ ∑ d ∈ D_ne1, (1 / (d : ℝ)) := by
      rw [← hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun d _ _ => by positivity
    linarith
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a := padicValNat 3 L
  let L' := L / 3 ^ a
  have h3a_dvd : 3 ^ a ∣ L := pow_padicValNat_dvd
  have hL_eq : 3 ^ a * L' = L := Nat.mul_div_cancel' h3a_dvd
  have hL'_ne0 : L' ≠ 0 := fun h0 => hL0 (by rw [← hL_eq, h0, mul_zero])
  have hL'_nd3 : ¬ (3 ∣ L') := by
    intro h3
    have hpow : 3 ^ (a + 1) ∣ L := by
      obtain ⟨c, hc⟩ := h3
      refine ⟨c, ?_⟩
      rw [← hL_eq, hc, pow_succ]; ring
    have hle : a + 1 ≤ a := (padicValNat_dvd_iff_le hL0).mp hpow
    omega
  have hsum_L_prod : ∑ d ∈ L.divisors, (1 / (d : ℝ)) =
      (∑ j ∈ Finset.range (a + 1), (1 / 3 : ℝ) ^ j) * ∑ u ∈ L'.divisors, (1 / (u : ℝ)) := by
    have h := sum_divisors_factor_split Nat.prime_three hL0 (rfl : a = padicValNat 3 L) hL'_nd3
      (fun d : ℕ => (1 : ℝ) / (d : ℝ)) (fun x y => by push_cast; rw [one_div_mul_one_div])
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div_pow]; push_cast; rfl
  let G : ℝ := ∑ j ∈ Finset.range (a + 1), (1 / 3 : ℝ) ^ j
  let T : ℝ := ∑ u ∈ L'.divisors, (1 / (u : ℝ))
  have hG_lt : G < 3 / 2 := by
    have hgeom : G * (1 - (1 / 3 : ℝ)) = 1 - (1 / 3 : ℝ) ^ (a + 1) := geom_sum_mul_sub (1 / 3 : ℝ) a
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (a + 1) := by positivity
    linarith
  have hT_pos : 0 < T := by
    have h1_mem : 1 ∈ L'.divisors := Nat.one_mem_divisors.mpr hL'_ne0
    have hle := Finset.single_le_sum (f := fun u : ℕ => (1 / (u : ℝ))) (fun _ _ => by positivity) h1_mem
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    change (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ T at hle
    linarith
  let D1_L := L.divisors.filter (fun d => d % 3 = 1)
  let D1_L' := L'.divisors.filter (fun u => u % 3 = 1)
  let D2_L' := L'.divisors.filter (fun u => u % 3 = 2)
  have hdisj' : Disjoint D1_L' D2_L' := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion' : D1_L' ∪ D2_L' = L'.divisors := by
    ext u; simp only [D1_L', D2_L', Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hu3 : ¬ (3 ∣ u) := fun h3 => hL'_nd3 (h3.trans h.1)
      have : u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases this with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hchi := chi3_sum_divisors_pos L' hL'_ne0 hL'_nd3
  have hchi_eq : ∑ u ∈ L'.divisors, (if u % 3 = 1 then (1 : ℝ) else if u % 3 = 2 then -1 else 0) / (u : ℝ) =
      ∑ u ∈ D1_L', (1 / (u : ℝ)) - ∑ u ∈ D2_L', (1 / (u : ℝ)) := by
    rw [← hunion', Finset.sum_union hdisj']
    have h1 : ∑ u ∈ D1_L', (if u % 3 = 1 then (1 : ℝ) else if u % 3 = 2 then -1 else 0) / (u : ℝ) =
        ∑ u ∈ D1_L', (1 / (u : ℝ)) := Finset.sum_congr rfl fun u hu => by
      have : u % 3 = 1 := (Finset.mem_filter.mp hu).2; simp [this]
    have h2 : ∑ u ∈ D2_L', (if u % 3 = 1 then (1 : ℝ) else if u % 3 = 2 then -1 else 0) / (u : ℝ) =
        -(∑ u ∈ D2_L', (1 / (u : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu2 : u % 3 = 2 := (Finset.mem_filter.mp hu).2
      simp [hu2, neg_div]
    rw [h1, h2]; ring
  have hT_split : T = ∑ u ∈ D1_L', (1 / (u : ℝ)) + ∑ u ∈ D2_L', (1 / (u : ℝ)) := by
    dsimp only [T]; rw [← hunion', Finset.sum_union hdisj']
  have hD1'_gt : T / 2 < ∑ u ∈ D1_L', (1 / (u : ℝ)) := by linarith
  have hD1_sub : D1_L' ⊆ D1_L := fun u hu => by
    simp only [D1_L', D1_L, Finset.mem_filter, Nat.mem_divisors] at hu ⊢
    exact ⟨⟨hu.1.1.trans ⟨3 ^ a, by rw [mul_comm]; exact hL_eq.symm⟩, hL0⟩, hu.2⟩
  have hD1_ge : T / 2 < ∑ d ∈ D1_L, (1 / (d : ℝ)) :=
    lt_of_lt_of_le hD1'_gt (Finset.sum_le_sum_of_subset_of_nonneg hD1_sub fun _ _ _ => by positivity)
  have hL_split : ∑ d ∈ L.divisors, (1 / (d : ℝ)) =
      ∑ d ∈ D1_L, (1 / (d : ℝ)) + ∑ d ∈ D_ne1, (1 / (d : ℝ)) := by
    have hdisj_L : Disjoint D1_L D_ne1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion_L : D1_L ∪ D_ne1 = L.divisors := by
      ext d; simp only [D1_L, D_ne1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h1 : d % 3 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h1⟩
    rw [← hunion_L, Finset.sum_union hdisj_L]
  have hDne1_lt : ∑ d ∈ D_ne1, (1 / (d : ℝ)) < (2 / 3 : ℝ) * ∑ d ∈ L.divisors, (1 / (d : ℝ)) := by
    have h1 : ∑ d ∈ D_ne1, (1 / (d : ℝ)) < (G - 1 / 2) * T := by
      have : ∑ d ∈ L.divisors, (1 / (d : ℝ)) = G * T := hsum_L_prod
      linarith
    have h2 : (G - 1 / 2) * T < (2 / 3 : ℝ) * (G * T) := by
      have h3 : G - 1 / 2 < (2 / 3 : ℝ) * G := by linarith
      nlinarith only [h3, hT_pos]
    linarith [hsum_L_prod]
  linarith

private lemma L_sum_divisors_ge_four_k {n m p q L k : ℕ}
    (hn0 : n ≠ 0) (hL0 : L ≠ 0) (hL3 : ¬ (3 ∣ L))
    (hp_mem : p ∈ n.primeFactors) (hq_mem : q ∈ n.primeFactors) (hpq : p < q)
    (hpf_eq : m.primeFactors = (n.primeFactors.erase q).erase p)
    (hpf12 : ∀ r ∈ n.primeFactors, r % 12 = 11)
    (hL_def : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
  suffices hR : 4 * ((k : ℝ) - 1 / (p : ℝ) - 1 / (q : ℝ)) < ∑ d ∈ L.divisors, (1 / (d : ℝ)) by
    have hcast : ((4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) : ℚ) : ℝ) <
        ((∑ d ∈ L.divisors, (1 / (d : ℚ)) : ℚ) : ℝ) := by
      push_cast; exact hR
    exact Rat.cast_lt.mp hcast
  have hsum_gt : (k : ℝ) < ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) := sum_real_gt_k hn0 hsum
  have hsplit : ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) =
      1 / (q : ℝ) + 1 / (p : ℝ) + ∑ r ∈ m.primeFactors, (1 / (r : ℝ)) := by
    rw [hpf_eq]
    have hq_erase := Finset.add_sum_erase n.primeFactors (fun r => (1 / (r : ℝ))) hq_mem
    have hp_in_er : p ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨by omega, hp_mem⟩
    have hp_erase := Finset.add_sum_erase (n.primeFactors.erase q) (fun r => (1 / (r : ℝ))) hp_in_er
    linarith
  have hm_sum_gt : (k : ℝ) - 1 / (p : ℝ) - 1 / (q : ℝ) < ∑ r ∈ m.primeFactors, (1 / (r : ℝ)) := by
    linarith
  let D1 := L.divisors.filter (fun d => d % 3 = 1)
  let D2 := L.divisors.filter (fun d => d % 3 = 2)
  have hdisj : Disjoint D1 D2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : D1 ∪ D2 = L.divisors := by
    ext d; simp only [D1, D2, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hd3 : ¬ (3 ∣ d) := fun h3 => hL3 (h3.trans h.1)
      have : d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases this with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hchi := chi3_sum_divisors_pos L hL0 hL3
  have hchi_eq : ∑ d ∈ L.divisors, (if d % 3 = 1 then (1 : ℝ) else if d % 3 = 2 then -1 else 0) / (d : ℝ) =
      ∑ d ∈ D1, (1 / (d : ℝ)) - ∑ d ∈ D2, (1 / (d : ℝ)) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ d ∈ D1, (if d % 3 = 1 then (1 : ℝ) else if d % 3 = 2 then -1 else 0) / (d : ℝ) =
        ∑ d ∈ D1, (1 / (d : ℝ)) := Finset.sum_congr rfl fun d hd => by
      have : d % 3 = 1 := (Finset.mem_filter.mp hd).2; simp [this]
    have h2 : ∑ d ∈ D2, (if d % 3 = 1 then (1 : ℝ) else if d % 3 = 2 then -1 else 0) / (d : ℝ) =
        -(∑ d ∈ D2, (1 / (d : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd2 : d % 3 = 2 := (Finset.mem_filter.mp hd).2
      simp [hd2, neg_div]
    rw [h1, h2]; ring
  have hsum_split : ∑ d ∈ L.divisors, (1 / (d : ℝ)) =
      ∑ d ∈ D1, (1 / (d : ℝ)) + ∑ d ∈ D2, (1 / (d : ℝ)) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hD2_lt : 2 * ∑ d ∈ D2, (1 / (d : ℝ)) < ∑ d ∈ L.divisors, (1 / (d : ℝ)) := by linarith
  have hmap_le : ∑ r ∈ m.primeFactors, (1 / (r : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ d ∈ D2, (1 / (d : ℝ)) := by
    have hterm_le : ∀ r ∈ m.primeFactors, (1 / (r : ℝ)) ≤ (1 / 2 : ℝ) * (1 / (((r - 1) / 2 : ℕ) : ℝ)) := fun r hr => by
      have hr_n : r ∈ n.primeFactors := by
        rw [hpf_eq] at hr
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
      have hr12 := hpf12 r hr_n
      have hd_pos : (0 : ℝ) < (((r - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (r - 1) / 2)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hr_eq : (r : ℝ) = 2 * (((r - 1) / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : r = 2 * ((r - 1) / 2) + 1)
      rw [one_div_mul_one_div, div_le_div_iff₀ hr_pos (by positivity)]
      linarith
    have hsum1 : ∑ r ∈ m.primeFactors, (1 / (r : ℝ)) ≤
        (1 / 2 : ℝ) * ∑ r ∈ m.primeFactors, (1 / (((r - 1) / 2 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hinj : Set.InjOn (fun r : ℕ => ((r - 1) / 2 : ℕ)) (m.primeFactors : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      dsimp only at heq
      have hr1_n : r1 ∈ n.primeFactors := by
        rw [hpf_eq] at hr1; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr1)
      have hr2_n : r2 ∈ n.primeFactors := by
        rw [hpf_eq] at hr2; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr2)
      have h1 := hpf12 r1 hr1_n
      have h2 := hpf12 r2 hr2_n
      omega
    have himg_sub : m.primeFactors.image (fun r : ℕ => ((r - 1) / 2 : ℕ)) ⊆ D2 := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
      have hr_n : r ∈ n.primeFactors := by
        rw [hpf_eq] at hr; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
      have hr12 := hpf12 r hr_n
      have hd_dvd : (r - 1) / 2 ∣ L := by rw [hL_def]; exact Finset.dvd_lcm hr
      simp only [D2, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hd_dvd, hL0⟩, by omega⟩
    have hsum_img : ∑ d ∈ m.primeFactors.image (fun r : ℕ => ((r - 1) / 2 : ℕ)), (1 / ((d : ℕ) : ℝ)) =
        ∑ r ∈ m.primeFactors, (1 / (((r - 1) / 2 : ℕ) : ℝ)) :=
      Finset.sum_image hinj
    have hsum2 : ∑ r ∈ m.primeFactors, (1 / (((r - 1) / 2 : ℕ) : ℝ)) ≤ ∑ d ∈ D2, (1 / (d : ℝ)) := by
      rw [← hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun d _ _ => by positivity
    linarith
  linarith

private lemma L_gt_sum_3reg (N hi p q : ℕ) (B : ℝ) (hhi_eq : 1226 + N = hi) (hq : 0 < q)
    (hcase :
      (3000 ≤ hi ∧ hi ≤ 56000 ∧
        (((hi : ℝ) - (1053 : ℝ)) / ((3000 : ℝ) - (1053 : ℝ))) ^ q < (2.718 : ℝ) ^ p ∧
        (1774 : ℝ) / 10000 + ((p : ℝ) * 16000000) / ((q : ℝ) * 92953320) = B) ∨
      (56000 ≤ hi ∧ hi ≤ 608000 ∧
        (((hi : ℝ) - (10100 : ℝ)) / ((56000 : ℝ) - (10100 : ℝ))) ^ q < (2.718 : ℝ) ^ p ∧
        (1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
          ((p : ℝ) * 16000000) / ((q : ℝ) * 111281340) = B) ∨
      (608000 ≤ hi ∧
        (((hi : ℝ) - (92716 : ℝ)) / ((608000 : ℝ) - (92716 : ℝ))) ^ q < (2.718 : ℝ) ^ p ∧
        (1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
          (18 * 16000000 : ℝ) / (7 * 111281340) +
          ((p : ℝ) * 16000000) / ((q : ℝ) * 129114240) = B))
    {P_gt : Finset ℕ} (hP_gt : ∀ r ∈ P_gt, r.Prime ∧ 10000 < r) (hcard : P_gt.card ≤ N) :
    ∑ r ∈ P_gt, (1 / (r : ℝ)) ≤ B := by
  let R16 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59}
  have hR16 : ∀ r ∈ R16, r < 60 := by decide
  have hR16_16 : R16.card = 16 := by decide
  have hR16_coef : (R16.card : ℝ) / 60 = 1 / ((15 : ℝ) / 4) := by
    have : (R16.card : ℝ) = 16 := by exact_mod_cast hR16_16
    rw [this]; norm_num
  let m := P_gt.card
  let e : Fin m ↪o ℕ := P_gt.orderEmbOfFin rfl
  have hsum_eq : ∑ r ∈ P_gt, (1 / (r : ℝ)) = ∑ i : Fin m, (1 / ((e i : ℕ) : ℝ)) := by
    have himg_eq : Finset.univ.image e = P_gt := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem P_gt rfl i
      · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
    rw [← himg_eq, Finset.sum_image (fun i1 _ i2 _ heq => e.injective heq)]
  let ub : ℕ → ℝ := fun j =>
    if j ≤ 3000 then (1 : ℝ) / 10000
    else if j ≤ 56000 then (16000000 : ℝ) / (92953320 * ((j : ℝ) - 1053))
    else if j ≤ 608000 then (16000000 : ℝ) / (111281340 * ((j : ℝ) - 10100))
    else (16000000 : ℝ) / (129114240 * ((j : ℝ) - 92716))
  have hub_nn : ∀ j : ℕ, 1227 ≤ j → 0 ≤ ub j := fun j hj => by
    simp only [ub]
    split_ifs
    · positivity
    · have : (1053 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1053 < j)
      have : (0 : ℝ) < (j : ℝ) - 1053 := by linarith only [this]
      positivity
    · have : (10100 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 10100 < j)
      have : (0 : ℝ) < (j : ℝ) - 10100 := by linarith only [this]
      positivity
    · have : (92716 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 92716 < j)
      have : (0 : ℝ) < (j : ℝ) - 92716 := by linarith only [this]
      positivity
  have hterm_le : ∀ i : Fin m, (1 / ((e i : ℕ) : ℝ)) ≤ ub (1227 + (i : ℕ)) := by
    intro i
    let j := 1227 + (i : ℕ)
    have hrank : j ≤ ((Finset.Icc 1 (e i)).filter (fun r => r.Prime ∧ r % 60 ∈ R16)).card := by
      have he_mem : e i ∈ P_gt := Finset.orderEmbOfFin_mem P_gt rfl i
      obtain ⟨_, he_gt⟩ := hP_gt (e i) he_mem
      let T0 := (Finset.Icc 1 10000).filter (fun r => r.Prime ∧ r % 60 ∈ R16)
      let Qi : Finset ℕ := (Finset.range ((i : ℕ) + 1)).attach.image
        (fun k => e ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
      have hT0_sub : T0 ⊆ (Finset.Icc 1 (e i)).filter (fun r => r.Prime ∧ r % 60 ∈ R16) := fun r hr => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        exact ⟨⟨hr.1.1, hr.1.2.trans he_gt.le⟩, hr.2⟩
      have hQi_sub : Qi ⊆ (Finset.Icc 1 (e i)).filter (fun r => r.Prime ∧ r % 60 ∈ R16) := fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
        have hk_le : (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin P_gt.card) ≤ i :=
          Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))
        obtain ⟨hk_pr, hk_gt⟩ := hP_gt (e ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
          (Finset.orderEmbOfFin_mem P_gt rfl _)
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk_pr.one_lt.le, e.monotone hk_le⟩, hk_pr, prime_gt_5_mod60_mem_R16 hk_pr (by omega)⟩
      have hdisj : Disjoint T0 Qi := Finset.disjoint_left.mpr fun r h1 h2 => by
        rw [Finset.mem_filter, Finset.mem_Icc] at h1
        rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
        obtain ⟨_, hk_gt⟩ := hP_gt (e ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
          (Finset.orderEmbOfFin_mem P_gt rfl _)
        omega
      have hQi_card : Qi.card = (i : ℕ) + 1 := by
        have hinj : Function.Injective (fun k : {x // x ∈ Finset.range ((i : ℕ) + 1)} =>
            e ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          intro k1 k2 heq
          have hfk := e.injective heq
          have hv : k1.1 = k2.1 := by simpa using congrArg Fin.val hfk
          exact Subtype.ext hv
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
      have hT0_card : 1226 ≤ T0.card := p60_16_10000_data
      calc j = 1226 + ((i : ℕ) + 1) := by dsimp [j]; ring
        _ ≤ T0.card + Qi.card := by omega
        _ = (T0 ∪ Qi).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ _ := Finset.card_le_card (Finset.union_subset hT0_sub hQi_sub)
    obtain ⟨he_pr, he_gt⟩ := hP_gt (e i) (Finset.orderEmbOfFin_mem P_gt rfl i)
    dsimp only [ub]
    split_ifs with h1 h2 h3
    · have : (10000 : ℝ) ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast he_gt.le
      exact one_div_le_one_div_of_le (by norm_num) this
    · have hfin := tail_fin_sel_bound R16 hR16 (e i) j 29 8 (1549222 / 1000000) (15 / 4) (by decide)
        (by norm_num) (by norm_num) hR16_coef d29_bound.1 d29_bound.2 (by rw [hR16_16]; omega) hrank he_pr.pos
      rw [show ((R16.card : ℝ) * ((8 : ℕ) : ℝ) ^ 2) = 16 * 64 by rw [show (R16.card : ℝ) = 16 by exact_mod_cast hR16_16]; norm_num,
        show ((29 : ℕ) : ℝ) + 16 * 64 = 1053 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 / 4 : ℝ) * (1549222 / 1000000) * ((j : ℝ) - 1053) =
        (92953320 * ((j : ℝ) - 1053)) / 16000000 by ring, one_div_div]
    · have hfin := tail_fin_sel_bound R16 hR16 (e i) j 100 25 (1854689 / 1000000) (15 / 4) (by decide)
        (by norm_num) (by norm_num) hR16_coef d100_bound.1 d100_bound.2 (by rw [hR16_16]; omega) hrank he_pr.pos
      rw [show ((R16.card : ℝ) * ((25 : ℕ) : ℝ) ^ 2) = 16 * 625 by rw [show (R16.card : ℝ) = 16 by exact_mod_cast hR16_16]; norm_num,
        show ((100 : ℕ) : ℝ) + 16 * 625 = 10100 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 / 4 : ℝ) * (1854689 / 1000000) * ((j : ℝ) - 10100) =
        (111281340 * ((j : ℝ) - 10100)) / 16000000 by ring, one_div_div]
    · have hfin := tail_fin_sel_bound R16 hR16 (e i) j 300 76 (2151904 / 1000000) (15 / 4) (by decide)
        (by norm_num) (by norm_num) hR16_coef d300_bound.1 d300_bound.2 (by rw [hR16_16]; omega) hrank he_pr.pos
      rw [show ((R16.card : ℝ) * ((76 : ℕ) : ℝ) ^ 2) = 16 * 5776 by rw [show (R16.card : ℝ) = 16 by exact_mod_cast hR16_16]; norm_num,
        show ((300 : ℕ) : ℝ) + 16 * 5776 = 92716 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 / 4 : ℝ) * (2151904 / 1000000) * ((j : ℝ) - 92716) =
        (129114240 * ((j : ℝ) - 92716)) / 16000000 by ring, one_div_div]
  have hsum_ub : ∑ i : Fin m, ub (1227 + (i : ℕ)) ≤ ∑ j ∈ Finset.Ioc 1226 hi, ub j := by
    have hbij : ∑ i : Fin m, ub (1227 + (i : ℕ)) = ∑ j ∈ Finset.Ioc 1226 (1226 + m), ub j := by
      refine Finset.sum_bij (fun i _ => 1227 + (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i _; rw [Finset.mem_Ioc]; omega
      · intro i1 _ i2 _ heq; ext; omega
      · intro j hj; rw [Finset.mem_Ioc] at hj
        refine ⟨⟨j - 1227, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro i _; rfl
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by omega : 1226 + m ≤ hi))
      fun j hj _ => ?_
    rw [Finset.mem_Ioc] at hj
    exact hub_nn j (by omega)
  have hsub_1226_3k : ∑ j ∈ Finset.Ioc 1226 3000, ub j = (1774 : ℝ) / 10000 := by
    have hterm : ∀ j ∈ Finset.Ioc 1226 3000, ub j = (1 : ℝ) / 10000 := fun j hj => by
      rw [Finset.mem_Ioc] at hj; simp [ub, hj.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc]
    norm_num
  have hcomb : ∑ j ∈ Finset.Ioc 1226 hi, ub j ≤ B := by
    rcases hcase with ⟨hhi_lo, hhi_hi, hpow, rfl⟩ | ⟨hhi_lo, hhi_hi, hpow, rfl⟩ | ⟨hhi_lo, hpow, rfl⟩
    · have htail := tail_Ioc_shift_bound ub 1053 3000 hi p q (16000000 / 92953320)
        (((p : ℝ) * 16000000) / ((q : ℝ) * 92953320))
        (by norm_num) hhi_lo hq (by norm_num) (fun j hj => by
          rw [Finset.mem_Ioc] at hj
          have h1 : ¬ j ≤ 3000 := by omega
          have h2 : j ≤ 56000 := by omega
          dsimp only [ub]; rw [if_neg h1, if_pos h2, div_eq_mul_inv, mul_inv_rev]; ring) hpow
        (le_of_eq (by ring))
      rw [sum_Ioc_split (by norm_num : 1226 ≤ 3000) hhi_lo]
      linarith only [hsub_1226_3k, htail]
    · have hsub_3k_56k : ∑ j ∈ Finset.Ioc 3000 56000, ub j ≤ (27 * 16000000 : ℝ) / (8 * 92953320) :=
        tail_Ioc_shift_bound ub 1053 3000 56000 27 8 (16000000 / 92953320) _
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
            rw [Finset.mem_Ioc] at hj
            have h1 : ¬ j ≤ 3000 := by omega
            dsimp only [ub]; rw [if_neg h1, if_pos hj.2, div_eq_mul_inv, mul_inv_rev]; ring) (by norm_num) (by norm_num)
      have htail := tail_Ioc_shift_bound ub 10100 56000 hi p q (16000000 / 111281340)
        (((p : ℝ) * 16000000) / ((q : ℝ) * 111281340))
        (by norm_num) hhi_lo hq (by norm_num) (fun j hj => by
          rw [Finset.mem_Ioc] at hj
          have h1 : ¬ j ≤ 3000 := by omega
          have h2 : ¬ j ≤ 56000 := by omega
          have h3 : j ≤ 608000 := by omega
          dsimp only [ub]; rw [if_neg h1, if_neg h2, if_pos h3, div_eq_mul_inv, mul_inv_rev]; ring) hpow
        (le_of_eq (by ring))
      rw [sum_Ioc_split (by norm_num : 1226 ≤ 3000) (by omega : 3000 ≤ hi)]
      rw [sum_Ioc_split (by norm_num : 3000 ≤ 56000) hhi_lo]
      linarith only [hsub_1226_3k, hsub_3k_56k, htail]
    · have hsub_3k_56k : ∑ j ∈ Finset.Ioc 3000 56000, ub j ≤ (27 * 16000000 : ℝ) / (8 * 92953320) :=
        tail_Ioc_shift_bound ub 1053 3000 56000 27 8 (16000000 / 92953320) _
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
            rw [Finset.mem_Ioc] at hj
            have h1 : ¬ j ≤ 3000 := by omega
            dsimp only [ub]; rw [if_neg h1, if_pos hj.2, div_eq_mul_inv, mul_inv_rev]; ring) (by norm_num) (by norm_num)
      have hsub_56k_608k : ∑ j ∈ Finset.Ioc 56000 608000, ub j ≤ (18 * 16000000 : ℝ) / (7 * 111281340) :=
        tail_Ioc_shift_bound ub 10100 56000 608000 18 7 (16000000 / 111281340) _
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
            rw [Finset.mem_Ioc] at hj
            have h1 : ¬ j ≤ 3000 := by omega
            have h2 : ¬ j ≤ 56000 := by omega
            dsimp only [ub]; rw [if_neg h1, if_neg h2, if_pos hj.2, div_eq_mul_inv, mul_inv_rev]; ring) (by norm_num) (by norm_num)
      have htail := tail_Ioc_shift_bound ub 92716 608000 hi p q (16000000 / 129114240)
        (((p : ℝ) * 16000000) / ((q : ℝ) * 129114240))
        (by norm_num) hhi_lo hq (by norm_num) (fun j hj => by
          rw [Finset.mem_Ioc] at hj
          have h1 : ¬ j ≤ 3000 := by omega
          have h2 : ¬ j ≤ 56000 := by omega
          have h3 : ¬ j ≤ 608000 := by omega
          dsimp only [ub]; rw [if_neg h1, if_neg h2, if_neg h3, div_eq_mul_inv, mul_inv_rev]; ring) hpow
        (le_of_eq (by ring))
      rw [sum_Ioc_split (by norm_num : 1226 ≤ 3000) (by omega : 3000 ≤ hi)]
      rw [sum_Ioc_split (by norm_num : 3000 ≤ 56000) (by omega : 56000 ≤ hi)]
      rw [sum_Ioc_split (by norm_num : 56000 ≤ 608000) hhi_lo]
      linarith only [hsub_1226_3k, hsub_3k_56k, hsub_56k_608k, htail]
  calc ∑ r ∈ P_gt, (1 / (r : ℝ)) = ∑ i : Fin m, (1 / ((e i : ℕ) : ℝ)) := hsum_eq
    _ ≤ ∑ i : Fin m, ub (1227 + (i : ℕ)) := Finset.sum_le_sum fun i _ => hterm_le i
    _ ≤ ∑ j ∈ Finset.Ioc 1226 hi, ub j := hsum_ub
    _ ≤ B := hcomb

private lemma prod_div_sub_one_le_exp {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp (∑ p ∈ S, (1 / ((p : ℝ) - 1))) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun p hp => by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := hS p hp; omega : 1 < p)
    positivity) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have heq : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by field_simp [hp1_ne]; ring
  rw [heq]
  exact Real.add_one_le_exp _



private lemma L_card_ge_of_gt_bound (Psm_num num N a b : ℕ) (B : ℝ) (P_base : Finset ℕ)
    (hPsm_pos : 0 < Psm_num) (hb : 0 < b) (hnum_pos : 0 < num)
    (hP_base_2 : ∀ x ∈ P_base, 2 ≤ x)
    (hP_base_prod : ∏ r ∈ P_base, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (Psm_num : ℝ) / 1000000)
    (hgt_bound : ∀ P_gt : Finset ℕ, (∀ r ∈ P_gt, r.Prime ∧ 10000 < r) → P_gt.card ≤ N →
      ∑ r ∈ P_gt, (1 / (r : ℝ)) ≤ B)
    (hexp_sum_le : (682664 : ℝ) / 1000000 + (10001 / 10000 : ℝ) * B ≤ (a : ℝ) / (b : ℝ))
    (hexp_pow : (2.7182818286 : ℝ) ^ a < (((num : ℝ) * 1000000) / (500 * (Psm_num : ℝ))) ^ b)
    {L : ℕ} (hsm_sub : L.primeFactors.filter (fun r => r ≤ 100) ⊆ P_base)
    (hprod : (num : ℝ) / 500 < ∏ l ∈ L.primeFactors, ((l : ℝ) / ((l : ℝ) - 1))) :
    N ≤ L.primeFactors.card := by
  by_contra hlt
  have hcard_lt : L.primeFactors.card ≤ N := by omega
  let P_sm := L.primeFactors.filter (fun r => r ≤ 100)
  let P_mid := L.primeFactors.filter (fun r => 100 < r ∧ r ≤ 10000)
  let P_gt := L.primeFactors.filter (fun r => 10000 < r)
  have hpart1 : L.primeFactors = P_sm ∪ (P_mid ∪ P_gt) := by
    ext r
    simp only [P_sm, P_mid, P_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hr
      by_cases h1 : r ≤ 100
      · exact Or.inl ⟨hr, h1⟩
      · by_cases h2 : r ≤ 10000
        · exact Or.inr (Or.inl ⟨hr, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hr, by omega⟩)
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hdisj1 : Disjoint P_sm (P_mid ∪ P_gt) := Finset.disjoint_left.mpr fun r h1 h2 => by
    simp only [P_sm, P_mid, P_gt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint P_mid P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hsm_prod : ∏ r ∈ P_sm, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (Psm_num : ℝ) / 1000000 := by
    have h1 := prod_le_superset_of_one_le (f := fun r : ℕ => (r : ℝ) / ((r : ℝ) - 1)) hsm_sub fun r hr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hP_base_2 r hr
      rw [one_le_div (by linarith only [hr2])]
      linarith only [hr2]
    exact h1.trans hP_base_prod
  have hmid_le : ∏ r ∈ P_mid, ((r : ℝ) / ((r : ℝ) - 1)) ≤
      Real.exp (∑ r ∈ P_mid, (1 / ((r : ℝ) - 1))) :=
    prod_div_sub_one_le_exp fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
  have hmid_sum : ∑ r ∈ P_mid, (1 / ((r : ℝ) - 1)) ≤ (682664 : ℝ) / 1000000 :=
    primes_101_10000_inv_m1 P_mid fun r hr => by
      simp only [P_mid, Finset.mem_filter] at hr
      exact ⟨Nat.prime_of_mem_primeFactors hr.1, hr.2.1, hr.2.2⟩
  have hgt_le : ∏ r ∈ P_gt, ((r : ℝ) / ((r : ℝ) - 1)) ≤
      Real.exp (∑ r ∈ P_gt, (1 / ((r : ℝ) - 1))) :=
    prod_div_sub_one_le_exp fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
  have hgt_m1 : ∑ r ∈ P_gt, (1 / ((r : ℝ) - 1)) ≤ (10001 / 10000 : ℝ) * ∑ r ∈ P_gt, (1 / (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_gt : 10000 < r := (Finset.mem_filter.mp hr).2
    have hrR : (10001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 10001 ≤ r)
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hgt_card : P_gt.card ≤ N :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard_lt
  have hgt_sum := hgt_bound P_gt (fun r hr => by
    simp only [P_gt, Finset.mem_filter] at hr
    exact ⟨Nat.prime_of_mem_primeFactors hr.1, hr.2⟩) hgt_card
  have hgt_sum_m1 : ∑ r ∈ P_gt, (1 / ((r : ℝ) - 1)) ≤ (10001 / 10000 : ℝ) * B :=
    hgt_m1.trans (mul_le_mul_of_nonneg_left hgt_sum (by norm_num))
  have hmid_gt_prod : (∏ r ∈ P_mid, ((r : ℝ) / ((r : ℝ) - 1))) * (∏ r ∈ P_gt, ((r : ℝ) / ((r : ℝ) - 1))) ≤
      Real.exp ((a : ℝ) / (b : ℝ)) := by
    calc (∏ r ∈ P_mid, ((r : ℝ) / ((r : ℝ) - 1))) * (∏ r ∈ P_gt, ((r : ℝ) / ((r : ℝ) - 1)))
        ≤ Real.exp (∑ r ∈ P_mid, (1 / ((r : ℝ) - 1))) * Real.exp (∑ r ∈ P_gt, (1 / ((r : ℝ) - 1))) :=
          mul_le_mul hmid_le hgt_le (Finset.prod_nonneg fun r hr => by
            have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
            exact div_nonneg (by linarith) (by linarith)) (Real.exp_nonneg _)
      _ = Real.exp (∑ r ∈ P_mid, (1 / ((r : ℝ) - 1)) + ∑ r ∈ P_gt, (1 / ((r : ℝ) - 1))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((a : ℝ) / (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hmid_sum, hgt_sum_m1, hexp_sum_le])
  have hPsmR_pos : (0 : ℝ) < (Psm_num : ℝ) := Nat.cast_pos.mpr hPsm_pos
  have hnumR_pos : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum_pos
  have hexp_lt : Real.exp ((a : ℝ) / (b : ℝ)) < ((num : ℝ) * 1000000) / (500 * (Psm_num : ℝ)) :=
    exp_rat_lt a b _ hb (by positivity) hexp_pow
  have hfull_lt : ∏ l ∈ L.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) < (num : ℝ) / 500 := by
    rw [hpart1, Finset.prod_union hdisj1, Finset.prod_union hdisj2]
    have hsm_nn : 0 ≤ ∏ r ∈ P_sm, ((r : ℝ) / ((r : ℝ) - 1)) :=
      Finset.prod_nonneg fun r hr => by
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
        exact div_nonneg (by linarith) (by linarith)
    have h1 : (∏ r ∈ P_sm, ((r : ℝ) / ((r : ℝ) - 1))) *
        ((∏ r ∈ P_mid, ((r : ℝ) / ((r : ℝ) - 1))) * (∏ r ∈ P_gt, ((r : ℝ) / ((r : ℝ) - 1)))) ≤
        ((Psm_num : ℝ) / 1000000) * Real.exp ((a : ℝ) / (b : ℝ)) :=
      mul_le_mul hsm_prod hmid_gt_prod (mul_nonneg
        (Finset.prod_nonneg fun r hr => by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
          exact div_nonneg (by linarith) (by linarith))
        (Finset.prod_nonneg fun r hr => by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
          exact div_nonneg (by linarith) (by linarith))) (by positivity)
    have h2 : ((Psm_num : ℝ) / 1000000) * Real.exp ((a : ℝ) / (b : ℝ)) <
        ((Psm_num : ℝ) / 1000000) * (((num : ℝ) * 1000000) / (500 * (Psm_num : ℝ))) :=
      mul_lt_mul_of_pos_left hexp_lt (by positivity)
    have h3 : ((Psm_num : ℝ) / 1000000) * (((num : ℝ) * 1000000) / (500 * (Psm_num : ℝ))) = (num : ℝ) / 500 := by
      field_simp [hPsmR_pos.ne']
    linarith only [h1, h2, h3]
  linarith only [hprod, hfull_lt]

private lemma sm_primeFactors_sub_P5 {L : ℕ} (hnot2 : ¬ (2 ∣ L)) (hL3 : ¬ (3 ∣ L)) :
    L.primeFactors.filter (fun r => r ≤ 100) ⊆
      ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  let P_all : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  intro r hr
  rw [Finset.mem_filter] at hr
  have hr_pr := Nat.prime_of_mem_primeFactors hr.1
  have hr_dvd := Nat.dvd_of_mem_primeFactors hr.1
  have hne2 : r ≠ 2 := fun h => hnot2 (h ▸ hr_dvd)
  have hne3 : r ≠ 3 := fun h => hL3 (h ▸ hr_dvd)
  by_cases hr5 : r = 5
  · subst hr5; decide
  · have hr7 : 7 ≤ r := by
      have hr2 := hr_pr.two_le
      by_contra hlt7
      have : r < 7 := by omega
      interval_cases r <;> first | exact absurd hr_pr (by decide) | omega
    have hr97 : r ≤ 97 := by
      by_contra h98
      have hlo : 98 ≤ r := by omega
      have hhi : r ≤ 100 := hr.2
      interval_cases r <;> exact absurd hr_pr (by decide)
    have h7 := prime_le_97_gt6_cases hr_pr hr7 hr97
    have hsub7 : ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) ⊆ P_all := by decide
    exact hsub7 h7

private lemma sm_primeFactors_sub_P3 {L : ℕ} (hnot2 : ¬ (2 ∣ L)) :
    L.primeFactors.filter (fun r => r ≤ 100) ⊆
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  let P_all : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  intro r hr
  rw [Finset.mem_filter] at hr
  have hr_pr := Nat.prime_of_mem_primeFactors hr.1
  have hr_dvd := Nat.dvd_of_mem_primeFactors hr.1
  have hne2 : r ≠ 2 := fun h => hnot2 (h ▸ hr_dvd)
  by_cases hr3 : r = 3
  · subst hr3; decide
  by_cases hr5 : r = 5
  · subst hr5; decide
  · have hr7 : 7 ≤ r := by
      have hr2 := hr_pr.two_le
      by_contra hlt7
      have : r < 7 := by omega
      interval_cases r <;> first | exact absurd hr_pr (by decide) | omega
    have hr97 : r ≤ 97 := by
      by_contra h98
      have hlo : 98 ≤ r := by omega
      have hhi : r ≤ 100 := hr.2
      interval_cases r <;> exact absurd hr_pr (by decide)
    have h7 := prime_le_97_gt6_cases hr_pr hr7 hr97
    have hsub7 : ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) ⊆ P_all := by decide
    exact hsub7 h7

private lemma prod_3_97_le :
    ∏ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ),
      ((p : ℝ) / ((p : ℝ) - 1)) ≤ (4155680 : ℝ) / 1000000 := by
  let P5 : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  have h3not : (3 : ℕ) ∉ P5 := by decide
  change ∏ p ∈ insert 3 P5, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (4155680 : ℝ) / 1000000
  rw [Finset.prod_insert h3not]
  have h5 := prod_5_97_data.1
  have h3val : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
  rw [h3val]
  linarith

private lemma L_prod_gt_of_divsum {L num : ℕ} (hL0 : L ≠ 0)
    (hdiv : (num : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ))) :
    (num : ℝ) / 500 < ∏ l ∈ L.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) := by
  have hR : (((num : ℚ) / 500 : ℚ) : ℝ) < ((∑ d ∈ L.divisors, (1 / (d : ℚ)) : ℚ) : ℝ) := by
    exact_mod_cast hdiv
  have hR' : (num : ℝ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℝ)) := by simpa using hR
  exact lt_of_lt_of_le hR' (sum_divisors_inv_le_prod_primeFactors L hL0)

private lemma two_over_p_lt_inv500 {n p q : ℕ} (hcard : 5000000 ≤ n.primeFactors.card)
    (hpq : p < q) (hmax : ∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) :
    1 / (p : ℚ) + 1 / (q : ℚ) < (1 : ℚ) / 500000 := by
  have hsub : n.primeFactors.erase q ⊆ Finset.Icc 1 p := fun r hr => by
    have ⟨hne, hr'⟩ := Finset.mem_erase.mp hr
    have hpr := Nat.prime_of_mem_primeFactors hr'
    exact Finset.mem_Icc.mpr ⟨hpr.pos, (hmax r hr').2 hne⟩
  have hcard_er : n.primeFactors.card - 1 ≤ (n.primeFactors.erase q).card := by
    by_cases hq : q ∈ n.primeFactors
    · rw [Finset.card_erase_of_mem hq]
    · rw [Finset.erase_eq_of_notMem hq]; omega
  have hp_ge : 4999999 ≤ p := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    omega
  have hpQ : (4999999 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge
  have hqQ : (p : ℚ) < (q : ℚ) := by exact_mod_cast hpq
  have h1 : 1 / (p : ℚ) ≤ 1 / 4999999 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 1 / (q : ℚ) ≤ 1 / 4999999 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith



/- ## Section 5: Branch helper lemmas -/

private lemma k_eq4_or_ge12 {k : ℕ} (hk4 : 4 ≤ k) (hk8 : k % 8 = 4) : k = 4 ∨ 12 ≤ k := by omega

private lemma mod12_of_mod3_mod4 {n : ℕ} (h4 : n % 4 = 3) (h3 : n % 3 = 1) : n % 12 = 7 := by omega

private lemma mod12_11_of_mod3_mod4 {n : ℕ} (h4 : n % 4 = 3) (h3 : n % 3 = 2) : n % 12 = 11 := by omega

private lemma mod24_21_of_mod8_mod3 {c : ℕ} (h8 : c % 8 = 5) (h3 : c % 3 = 0) : c % 24 = 21 := by omega

private lemma mod48_branch_of_mod16_mod3 {m A : ℕ}
    (hmA16 : (m % 8 = 7 ∧ A % 16 = 1) ∨ (m % 8 = 3 ∧ A % 16 = 9)) (hA3 : A % 3 = 1) :
    A % 24 = 1 ∧ ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) := by
  rcases hmA16 with ⟨hm8, hA16⟩ | ⟨hm8, hA16⟩
  · exact ⟨by omega, Or.inl ⟨hm8, by omega⟩⟩
  · exact ⟨by omega, Or.inr ⟨hm8, by omega⟩⟩

private lemma mod3_card_of_sum24 {c k n s : ℕ} (hsum24 : s % 24 = (k + n) % 24)
    (hs3 : s % 3 = (2 * c) % 3) (hn3 : n % 3 = 2) : c % 3 = (2 * k + 1) % 3 := by omega

private lemma mod3_eq1_of_dvd_sub1 {n r : ℕ} (hn0 : n ≠ 0) (hr_dvd : r ∣ n) (hr12 : r % 12 = 7)
    (hdiv : r * (r - 1) ∣ n / r - 1) : n % 3 = 1 := by
  have hmul : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
  have hnr_pos : 1 ≤ n / r :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
  have h3_dvd : 3 ∣ n / r - 1 :=
    (show 3 ∣ r * (r - 1) from dvd_mul_of_dvd_right (by omega : 3 ∣ r - 1) r).trans hdiv
  have h3m : (n / r - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
  have hnr3 : (n / r) % 3 = 1 := by
    have h1 : n / r = (n / r - 1) + 1 := (Nat.sub_add_cancel hnr_pos).symm
    rw [h1, Nat.add_mod, h3m]
  have hr3 : r % 3 = 1 := by omega
  rw [← hmul, Nat.mul_mod, hr3, hnr3]

private lemma A_mod3_eq1_of_all11 {m p q A : ℕ} (hm3 : m % 3 = 2) (hp3 : p % 3 = 2) (hq3 : q % 3 = 2)
    (hbal : A * (p * q) + 1 = m * (p + q)) : A % 3 = 1 := by
  have h := congrArg (· % 3) hbal
  rw [Nat.add_mod, Nat.mul_mod A (p * q), Nat.mul_mod p q,
    Nat.mul_mod m (p + q), Nat.add_mod p q, hm3, hp3, hq3] at h
  omega

private lemma card_ge_46_H1 {n : ℕ} (hn0 : n ≠ 0) (hn3 : ¬ (3 ∣ n))
    (hpf : ∀ r ∈ n.primeFactors, 7 ≤ r ∧ r % 4 = 3)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = ((4 : ℕ) : ℚ)) :
    10 ^ 46 ≤ n.primeFactors.card :=
  card_ge_R8_gen 46 43 4 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn3 hpf hsum

private lemma card_ge_1800_H2 {n : ℕ} (hn0 : n ≠ 0)
    (hpf12 : ∀ r ∈ n.primeFactors, r % 12 = 11)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = ((4 : ℕ) : ℚ)) :
    10 ^ 1800 ≤ n.primeFactors.card :=
  card_ge_R4_11_gen 1800 1797 4 23 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hpf12 hsum

private lemma card_ge_55000_H3 {n k : ℕ} (hn0 : n ≠ 0) (hn3 : ¬ (3 ∣ n)) (hk12 : 12 ≤ k)
    (hpf : ∀ r ∈ n.primeFactors, 7 ≤ r ∧ r % 4 = 3)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    10 ^ 55000 ≤ n.primeFactors.card := by
  have hkR : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  have hlt : (368796 : ℝ) / 1000000 + (456551 : ℝ) / 1000000 +
      2 * ((1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * (((29 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) < (k : ℝ) := by
    have : (368796 : ℝ) / 1000000 + (456551 : ℝ) / 1000000 +
      2 * ((1482560 : ℝ) / 1000000 + (14 / 25 : ℝ) * (((29 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) < (12 : ℝ) := by norm_num
    linarith only [this, hkR]
  exact card_ge_R8_gen 55000 54997 k 29 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt
    hn0 hn3 hpf hsum

private lemma card_ge_2600M_H4 {n k : ℕ} (hn0 : n ≠ 0) (hk12 : 12 ≤ k)
    (hpf12 : ∀ r ∈ n.primeFactors, r % 12 = 11)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    10 ^ 2600000000 ≤ n.primeFactors.card := by
  have hkR : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  have hlt : (368796 : ℝ) / 1000000 + (1482560 : ℝ) / 1000000 +
      (14 / 25 : ℝ) * (((18 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) < (k : ℝ) := by
    have : (368796 : ℝ) / 1000000 + (1482560 : ℝ) / 1000000 +
      (14 / 25 : ℝ) * (((18 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) < (12 : ℝ) := by norm_num
    linarith only [this, hkR]
  exact card_ge_R4_11_gen 2600000000 2599999997 k 18 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt
    hn0 hpf12 hsum

private lemma L_card_ge_5000_H1 {L : ℕ} (hL0 : L ≠ 0) (hnot2 : ¬ (2 ∣ L))
    (hdiv : (5999 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ))) :
    5000 ≤ L.primeFactors.card :=
  L_card_ge_of_gt_bound 4155680 5999 5000 18 17
    ((1774 : ℝ) / 10000 + (((1 : ℕ) : ℝ) * 16000000) / (((1 : ℕ) : ℝ) * 92953320))
    {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
    (by norm_num) (by norm_num) (by norm_num) (by decide) prod_3_97_le
    (fun P_gt hP_gt hcard => L_gt_sum_3reg 5000 6226 1 1 _ (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num, by norm_num, rfl⟩) hP_gt hcard)
    (by norm_num) (by norm_num) (sm_primeFactors_sub_P3 hnot2) (L_prod_gt_of_divsum hL0 hdiv)

private lemma L_card_ge_350k_H2 {L : ℕ} (hL0 : L ≠ 0) (hnot2 : ¬ (2 ∣ L)) (hL3 : ¬ (3 ∣ L))
    (hdiv : (7999 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ))) :
    350000 ≤ L.primeFactors.card :=
  L_card_ge_of_gt_bound 2770453 7999 350000 7 4
    ((1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
      ((15 : ℝ) * 16000000) / ((7 : ℝ) * 111281340))
    {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
    (by norm_num) (by norm_num) (by norm_num) (by decide) prod_5_97_data.1
    (fun P_gt hP_gt hcard => L_gt_sum_3reg 350000 351226 15 7 _ (by norm_num) (by norm_num)
      (Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num, rfl⟩)) hP_gt hcard)
    (by norm_num) (by norm_num) (sm_primeFactors_sub_P5 hnot2 hL3) (L_prod_gt_of_divsum hL0 hdiv)

private lemma L_card_ge_7500k_H3 {L : ℕ} (hL0 : L ≠ 0) (hnot2 : ¬ (2 ∣ L))
    (hdiv : (17999 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ))) :
    7500000 ≤ L.primeFactors.card :=
  L_card_ge_of_gt_bound 4155680 17999 7500000 15 7
    ((1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
      (18 * 16000000 : ℝ) / (7 * 111281340) +
      ((8 : ℝ) * 16000000) / ((3 : ℝ) * 129114240))
    {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
    (by norm_num) (by norm_num) (by norm_num) (by decide) prod_3_97_le
    (fun P_gt hP_gt hcard => L_gt_sum_3reg 7500000 7501226 8 3 _ (by norm_num) (by norm_num)
      (Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩)) hP_gt hcard)
    (by norm_num) (by norm_num) (sm_primeFactors_sub_P3 hnot2) (L_prod_gt_of_divsum hL0 hdiv)

private lemma L_card_ge_2B_H4 {L : ℕ} (hL0 : L ≠ 0) (hnot2 : ¬ (2 ∣ L)) (hL3 : ¬ (3 ∣ L))
    (hdiv : (23999 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ))) :
    2000000000 ≤ L.primeFactors.card :=
  L_card_ge_of_gt_bound 2770453 23999 2000000000 37 13
    ((1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
      (18 * 16000000 : ℝ) / (7 * 111281340) +
      ((25 : ℝ) * 16000000) / ((3 : ℝ) * 129114240))
    {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
    (by norm_num) (by norm_num) (by norm_num) (by decide) prod_5_97_data.1
    (fun P_gt hP_gt hcard => L_gt_sum_3reg 2000000000 2000001226 25 3 _ (by norm_num) (by norm_num)
      (Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩)) hP_gt hcard)
    (by norm_num) (by norm_num) (sm_primeFactors_sub_P5 hnot2 hL3) (L_prod_gt_of_divsum hL0 hdiv)



/- ## Section 5: The four strengthened sub-hypotheses -/

/-- Branch 1 (`k = 4`, `∃ r ∈ n.primeFactors, r % 12 = 7`): `n % 12 = 7`, `10 ^ 46 ≤ ω(n)`,
`5000 ≤ ω(L)`, universal cofactor/Borwein bounds, and `3 * (4 - 1/p - 1/q) < ∑_{d ∣ L} 1/d`. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 7 →
    n.primeFactors.card % 8 = 5 → 10 ^ 46 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
    (∃ r ∈ n.primeFactors, r % 12 = 7) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∑ p ∈ n.primeFactors, p) % 24 = (4 + n) % 24 →
    ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = 4 →
    (∃ p q m D A L : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = 4 * m ∧
      m % 4 = 3 ∧ A % 8 = 1 ∧ A % 3 ≠ 2 ∧
      4 ∣ A * p - m ∧ 4 ∣ A * q - m ∧ 16 ∣ m ^ 2 - A ∧
      ((m % 8 = 7 ∧ A % 16 = 1) ∨ (m % 8 = 3 ∧ A % 16 = 9)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      3 * ((4 : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      5000 ≤ L.primeFactors.card) →
    False

/-- Branch 2 (`k = 4`, `∀ p ∈ n.primeFactors, p % 12 = 11`): `n % 12 = 11`, `ω(n) % 24 = 21`,
`10 ^ 1800 ≤ ω(n)`, `¬ (3 ∣ L)`, `A % 24 = 1`, `350000 ≤ ω(L)`, and
`4 * (4 - 1/p - 1/q) < ∑_{d ∣ L} 1/d`. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 11 →
    n.primeFactors.card % 24 = 21 → 10 ^ 1800 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∑ p ∈ n.primeFactors, p) % 24 = (4 + n) % 24 →
    ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = 4 →
    (∃ p q m D A L : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = 4 * m ∧
      m % 12 = 11 ∧ A % 24 = 1 ∧
      4 ∣ A * p - m ∧ 4 ∣ A * q - m ∧ 16 ∣ m ^ 2 - A ∧
      ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      4 * ((4 : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      350000 ≤ L.primeFactors.card) →
    False

/-- Branch 3 (`12 ≤ k`, `∃ r ∈ n.primeFactors, r % 12 = 7`): `n % 12 = 7`, `10 ^ 55000 ≤ ω(n)`,
`7500000 ≤ ω(L)`, universal cofactor/Borwein bounds, and `3 * (k - 1/p - 1/q) < ∑_{d ∣ L} 1/d`. -/
def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 7 →
    n.primeFactors.card % 8 = 5 → 10 ^ 55000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
    (∃ r ∈ n.primeFactors, r % 12 = 7) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k p q m D A L : ℕ,
      12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧
      ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      m % 4 = 3 ∧ A % 8 = 1 ∧ A % 3 ≠ 2 ∧
      4 ∣ A * p - m ∧ 4 ∣ A * q - m ∧ 16 ∣ m ^ 2 - A ∧
      ((m % 8 = 7 ∧ A % 16 = 1) ∨ (m % 8 = 3 ∧ A % 16 = 9)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      3 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      7500000 ≤ L.primeFactors.card) →
    False

/-- Branch 4 (`12 ≤ k`, `∀ p ∈ n.primeFactors, p % 12 = 11`): `n % 12 = 11`,
`ω(n) % 3 = (2 * k + 1) % 3`, `10 ^ 2600000000 ≤ ω(n)`, `¬ (3 ∣ L)`, `A % 24 = 1`,
`2000000000 ≤ ω(L)`, and `4 * (k - 1/p - 1/q) < ∑_{d ∣ L} 1/d`. -/
def H4 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 11 →
    n.primeFactors.card % 8 = 5 → 10 ^ 2600000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k p q m D A L : ℕ,
      12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧
      n.primeFactors.card % 3 = (2 * k + 1) % 3 ∧
      ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      m % 12 = 11 ∧ A % 24 = 1 ∧
      4 ∣ A * p - m ∧ 4 ∣ A * q - m ∧ 16 ∣ m ^ 2 - A ∧
      ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      2000000000 ≤ L.primeFactors.card) →
    False



lemma main_core {n k : ℕ}
    (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (hcomp : n.Composite) (hsqf : Squarefree n) (hodd : Odd n) (hn3 : ¬ (3 ∣ n))
    (hn4 : n % 4 = 3) (hcard8 : n.primeFactors.card % 8 = 5) (hcard5m : 5000000 ≤ n.primeFactors.card)
    (hpf : ∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3)
    (hpdiv : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1))
    (hnorm : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1)))
    (hk4 : 4 ≤ k) (hk8 : k % 8 = 4)
    (hsum24 : (∑ p ∈ n.primeFactors, p) % 24 = (k + n) % 24)
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) : False := by
  have hn0 : n ≠ 0 := hsqf.ne_zero
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := n.primeFactors.max' hne
  have hq_mem : q ∈ n.primeFactors := Finset.max'_mem n.primeFactors hne
  have hne_er : (n.primeFactors.erase q).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hq_mem]
    omega
  let p := (n.primeFactors.erase q).max' hne_er
  have hp_in_er : p ∈ n.primeFactors.erase q := Finset.max'_mem _ hne_er
  have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp_in_er
  have hp_ne_q : p ≠ q := (Finset.mem_erase.mp hp_in_er).1
  have hmax : ∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p) := fun r hr =>
    ⟨Finset.le_max' n.primeFactors r hr, fun hne' =>
      Finset.le_max' (n.primeFactors.erase q) r (Finset.mem_erase.mpr ⟨hne', hr⟩)⟩
  have hpq : p < q := lt_of_le_of_ne (hmax p hp_mem).1 hp_ne_q
  let m := n / (p * q)
  let D := ∑ r ∈ m.primeFactors, m / r
  let A := m - D % m
  let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
  have hpq_dvd : p * q ∣ n :=
    ((Nat.coprime_primes hp_pr hq_pr).mpr hp_ne_q).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hm_eq : m * (p * q) = n := by
    dsimp only [m]; rw [mul_comm]; exact Nat.mul_div_cancel' hpq_dvd
  have hm0 : m ≠ 0 := fun h0 => hn0 (by rw [← hm_eq, h0, zero_mul])
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hsqf_m : Squarefree m := hsqf.squarefree_of_dvd ⟨p * q, hm_eq.symm⟩
  have hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p :=
    (cofactor_pf_eq hsqf hp_mem hq_mem hpq).1
  have hm_pf_sub : m.primeFactors ⊆ n.primeFactors := fun r hr => by
    rw [hm_pf_eq] at hr
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hm_pf_card : m.primeFactors.card = n.primeFactors.card - 2 := by
    rw [hm_pf_eq, Finset.card_erase_of_mem hp_in_er, Finset.card_erase_of_mem hq_mem]
    omega
  have hm_ne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hm_prod : ∏ r ∈ m.primeFactors, r = m := prod_pf_of_sqf hsqf_m hm0
  have hm4 : m % 4 = 3 := by
    rw [← hm_prod, prod_mod4_of_all_mod4_eq3 m.primeFactors (fun r hr => (hpf r (hm_pf_sub hr)).2)]
    have hodd_c : m.primeFactors.card % 2 ≠ 0 := by omega
    simp [hodd_c]
  have hm3 : ¬ (3 ∣ m) := fun h3 => hn3 (h3.trans ⟨p * q, hm_eq.symm⟩)
  have hp3 : ¬ (3 ∣ p) := fun h3 => hn3 (h3.trans hp_dvd)
  have hq3 : ¬ (3 ∣ q) := fun h3 => hn3 (h3.trans hq_dvd)
  have hp4 : p % 4 = 3 := (hpf p hp_mem).2
  have hq4 : q % 4 = 3 := (hpf q hq_mem).2
  have hp_ge7 : 7 ≤ p := (hpf p hp_mem).1
  -- Sum identity: k * m * (p * q) + 1 = m * (p + q) + p * q * D
  have hsum_rel : k * m * (p * q) + 1 = m * (p + q) + p * q * D := by
    have hsum_nat := sum_div_eq_mul_add_one hn0 hsum
    have hsplit : ∑ r ∈ n.primeFactors, n / r = n / q + n / p + ∑ r ∈ m.primeFactors, n / r := by
      rw [hm_pf_eq]
      have hq_er := Finset.add_sum_erase n.primeFactors (fun r => n / r) hq_mem
      have hp_er := Finset.add_sum_erase (n.primeFactors.erase q) (fun r => n / r) hp_in_er
      linarith
    have hnq : n / q = m * p := by
      have : n = m * p * q := by linarith [hm_eq, show m * (p * q) = m * p * q by ring]
      rw [this, Nat.mul_div_cancel _ hq_pr.pos]
    have hnp : n / p = m * q := by
      have : n = m * q * p := by linarith [hm_eq, show m * (p * q) = m * q * p by ring]
      rw [this, Nat.mul_div_cancel _ hp_pr.pos]
    have hmr : ∑ r ∈ m.primeFactors, n / r = p * q * D := by
      dsimp only [D]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_dvd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
      have hr_pos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
      rw [← hm_eq, Nat.mul_div_right_comm hr_dvd (p * q), mul_comm]
    have hkn : k * n = k * m * (p * q) := by rw [← hm_eq]; ring
    linarith [hsum_nat, hsplit, hnq, hnp, hmr, hkn, show m * p + m * q = m * (p + q) by ring]
  have ⟨hbal, hDA, hAp_lt_2m, hA_lt_m, hA8, hA3, h4p, h4q, h16, hmA16⟩ :=
    cofactor_balance_and_mods hm_pos hm3 hm4 hp4 hq4 hp3 hq3 hpq hp_ge7 rfl hsum_rel
  -- L divisibility, parity, and discriminant divisibility
  have hkors : ∀ r ∈ m.primeFactors, r - 1 ∣ n - 1 := fun r hr => by
    have hr_n := hm_pf_sub hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr_n
    have hr1_dvd_nr : r - 1 ∣ n / r - 1 := (dvd_mul_left (r - 1) r).trans (hpdiv r hr_n)
    have hmul : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
    have hnr_pos : 1 ≤ n / r :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
    have hnr_ge : n / r = 1 + (n / r - 1) := (Nat.add_sub_of_le hnr_pos).symm
    have hr_ge : r = 1 + (r - 1) := (Nat.add_sub_of_le (Nat.prime_of_mem_primeFactors hr_n).one_lt.le).symm
    have hn_eq_rhs : n = 1 + ((r - 1) + r * (n / r - 1)) := by
      calc n = r * (n / r) := hmul.symm
        _ = r * (1 + (n / r - 1)) := by rw [← hnr_ge]
        _ = r + r * (n / r - 1) := by ring
        _ = (1 + (r - 1)) + r * (n / r - 1) := by rw [← hr_ge]
        _ = 1 + ((r - 1) + r * (n / r - 1)) := by ring
    have hident : n - 1 = (r - 1) + r * (n / r - 1) := by
      conv_lhs => rw [hn_eq_rhs]
      rw [Nat.add_sub_cancel_left]
    rw [hident]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hr1_dvd_nr r)
  have h2L_dvd : 2 * L ∣ n - 1 :=
    twice_halfKorseltLcm_dvd_ne hm_ne
      (fun r hr => Nat.odd_iff.mpr (by have := (hpf r (hm_pf_sub hr)).2; omega))
      hkors
  have hnot2_L : ¬ (2 ∣ L) :=
    not_prime_dvd_finset_lcm Nat.prime_two m.primeFactors (fun r => (r - 1) / 2) fun r hr => by
      have := (hpf r (hm_pf_sub hr)).2
      omega
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0] at hnot2_L
    exact hnot2_L (dvd_zero 2)
  have hdisc : (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) := by
    have hL_dvd_n1 : L ∣ n - 1 := (dvd_mul_left L 2).trans h2L_dvd
    have hL_dvd_Z : (L : ℤ) ∣ (m : ℤ) * ((p : ℤ) * q) - 1 := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have h := Int.natCast_dvd_natCast.mpr hL_dvd_n1
      rw [Nat.cast_sub hn1, Nat.cast_one, ← hm_eq] at h
      simpa using h
    have hbalZ : (A : ℤ) * ((p : ℤ) * q) + 1 = (m : ℤ) * ((p : ℤ) + q) := by exact_mod_cast hbal
    exact cofactor_discriminant_square hbalZ hL_dvd_Z
  have ⟨hcop_Am, hcop_m2L, hm_lt_Ap, h2m_lt_Aq, hhyp, hq1_dvd, hp1_dvd,
    h2q_lt_m, h8p_lt_3A2, h8m_lt_3A3, h32n_lt_A8, hdiff_bound⟩ :=
    cofactor_borwein_bounds hm_pos hm4 hp4 hq4 hp_ge7 hpq hm_eq hbal hAp_lt_2m hA_lt_m hA8
      h2L_dvd (hpdiv p hp_mem) (hpdiv q hq_mem)
  have hten_n : 10 ^ n.primeFactors.card < n := ten_pow_card_lt_n_ge7 hsqf hn0 hpf (by omega)
  have hdiv3 := L_sum_divisors_ge_three_k hn0 hn3 hL0 hp_mem hq_mem hpq hm_pf_eq hpf rfl hsum
  have h2p_lt := two_over_p_lt_inv500 hcard5m hpq hmax
  -- 4-way split on (k = 4 vs 12 ≤ k) × (∃ r ∈ P, r % 12 = 7 vs ∀ r ∈ P, r % 12 = 11)
  rcases k_eq4_or_ge12 hk4 hk8 with rfl | hk12
  · by_cases hall11 : ∀ r ∈ n.primeFactors, r % 12 = 11
    · -- Branch H2: k = 4, all p % 12 = 11
      have hn3_2 : n % 3 = 2 := by
        rw [← prod_pf_of_sqf hsqf hn0, prod_mod3_of_all_mod3_eq2 n.primeFactors (fun r hr => by have := hall11 r hr; omega)]
        have hodd_c : n.primeFactors.card % 2 ≠ 0 := by omega
        simp [hodd_c]
      have hn12 : n % 12 = 11 := mod12_11_of_mod3_mod4 hn4 hn3_2
      have hcard3 : n.primeFactors.card % 3 = 0 := by
        have hs3 := sum_mod3_of_all_mod3_eq2 n.primeFactors (fun r hr => by have := hall11 r hr; omega)
        have h := mod3_card_of_sum24 hsum24 hs3 hn3_2
        exact h
      have hcard24 : n.primeFactors.card % 24 = 21 := mod24_21_of_mod8_mod3 hcard8 hcard3
      have hm3_2 : m % 3 = 2 := by
        rw [← hm_prod, prod_mod3_of_all_mod3_eq2 m.primeFactors (fun r hr => by have := hall11 r (hm_pf_sub hr); omega)]
        have hodd_c : m.primeFactors.card % 2 ≠ 0 := by omega
        simp [hodd_c]
      have hm12 : m % 12 = 11 := mod12_11_of_mod3_mod4 hm4 hm3_2
      have hA3_1 : A % 3 = 1 :=
        A_mod3_eq1_of_all11 hm3_2 (by have := hall11 p hp_mem; omega) (by have := hall11 q hq_mem; omega) hbal
      have ⟨hA24, hmA48⟩ := mod48_branch_of_mod16_mod3 hmA16 hA3_1
      have hnot3_L : ¬ (3 ∣ L) :=
        not_prime_dvd_finset_lcm Nat.prime_three m.primeFactors (fun r => (r - 1) / 2) fun r hr => by
          have := hall11 r (hm_pf_sub hr)
          omega
      have hdiv4 := L_sum_divisors_ge_four_k hn0 hL0 hnot3_L hp_mem hq_mem hpq hm_pf_eq hall11 rfl hsum
      have hdiv4' : 4 * ((4 : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
        simpa using hdiv4
      have hdiv_num : (7999 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by linarith only [hdiv4', h2p_lt]
      have hLcard : 350000 ≤ L.primeFactors.card := L_card_ge_350k_H2 hL0 hnot2_L hnot3_L hdiv_num
      have hten_L : 10 ^ L.primeFactors.card < L := ten_pow_card_lt_L_odd hL0 hnot2_L (by omega)
      have hcard_big : 10 ^ 1800 ≤ n.primeFactors.card := card_ge_1800_H2 hn0 hall11 hsum
      exact h2 n hcomp hsqf hodd hn3 hn12 hcard24 hcard_big hall11 hpdiv hnorm hsum24 (by simpa using hsum)
        ⟨p, q, m, D, A, L, hp_mem, hq_mem, hpq, hmax, rfl, rfl, rfl, rfl,
          hbal, hDA, hm12, hA24, h4p, h4q, h16, hmA48, hcop_Am, hcop_m2L,
          hm_lt_Ap, hAp_lt_2m, h2m_lt_Aq, hhyp, hq1_dvd, hp1_dvd,
          h2q_lt_m, h8p_lt_3A2, h8m_lt_3A3, h32n_lt_A8, hdiff_bound,
          h2L_dvd, hnot2_L, hnot3_L, hdisc, hten_n, hten_L, hdiv4', hLcard⟩
    · -- Branch H1: k = 4, ∃ r ∈ P, r % 12 = 7
      have hex7 : ∃ r ∈ n.primeFactors, r % 12 = 7 := by
        push Not at hall11
        obtain ⟨r, hr, hne11⟩ := hall11
        have hpr := Nat.prime_of_mem_primeFactors hr
        have hdvd := Nat.dvd_of_mem_primeFactors hr
        have hne3 : r ≠ 3 := fun h3 => hn3 (h3 ▸ hdvd)
        have h3nd : ¬ (3 ∣ r) := fun h3 => hne3 ((hpr.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm
        have h4 := (hpf r hr).2
        exact ⟨r, hr, by omega⟩
      obtain ⟨r0, hr0_mem, hr0_12⟩ := hex7
      have hn3_1 : n % 3 = 1 :=
        mod3_eq1_of_dvd_sub1 hn0 (Nat.dvd_of_mem_primeFactors hr0_mem) hr0_12 (hpdiv r0 hr0_mem)
      have hn12 : n % 12 = 7 := mod12_of_mod3_mod4 hn4 hn3_1
      have hdiv3' : 3 * ((4 : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
        simpa using hdiv3
      have hdiv_num : (5999 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by linarith only [hdiv3', h2p_lt]
      have hLcard : 5000 ≤ L.primeFactors.card := L_card_ge_5000_H1 hL0 hnot2_L hdiv_num
      have hten_L : 10 ^ L.primeFactors.card < L := ten_pow_card_lt_L_odd hL0 hnot2_L (by omega)
      have hcard_big : 10 ^ 46 ≤ n.primeFactors.card := card_ge_46_H1 hn0 hn3 hpf hsum
      exact h1 n hcomp hsqf hodd hn3 hn12 hcard8 hcard_big hpf ⟨r0, hr0_mem, hr0_12⟩ hpdiv hnorm hsum24
        (by simpa using hsum)
        ⟨p, q, m, D, A, L, hp_mem, hq_mem, hpq, hmax, rfl, rfl, rfl, rfl,
          hbal, hDA, hm4, hA8, hA3, h4p, h4q, h16, hmA16, hcop_Am, hcop_m2L,
          hm_lt_Ap, hAp_lt_2m, h2m_lt_Aq, hhyp, hq1_dvd, hp1_dvd,
          h2q_lt_m, h8p_lt_3A2, h8m_lt_3A3, h32n_lt_A8, hdiff_bound,
          h2L_dvd, hnot2_L, hdisc, hten_n, hten_L, hdiv3', hLcard⟩
  · by_cases hall11 : ∀ r ∈ n.primeFactors, r % 12 = 11
    · -- Branch H4: 12 ≤ k, all p % 12 = 11
      have hn3_2 : n % 3 = 2 := by
        rw [← prod_pf_of_sqf hsqf hn0, prod_mod3_of_all_mod3_eq2 n.primeFactors (fun r hr => by have := hall11 r hr; omega)]
        have hodd_c : n.primeFactors.card % 2 ≠ 0 := by omega
        simp [hodd_c]
      have hn12 : n % 12 = 11 := mod12_11_of_mod3_mod4 hn4 hn3_2
      have hcard3 : n.primeFactors.card % 3 = (2 * k + 1) % 3 := by
        have hs3 := sum_mod3_of_all_mod3_eq2 n.primeFactors (fun r hr => by have := hall11 r hr; omega)
        exact mod3_card_of_sum24 hsum24 hs3 hn3_2
      have hm3_2 : m % 3 = 2 := by
        rw [← hm_prod, prod_mod3_of_all_mod3_eq2 m.primeFactors (fun r hr => by have := hall11 r (hm_pf_sub hr); omega)]
        have hodd_c : m.primeFactors.card % 2 ≠ 0 := by omega
        simp [hodd_c]
      have hm12 : m % 12 = 11 := mod12_11_of_mod3_mod4 hm4 hm3_2
      have hA3_1 : A % 3 = 1 :=
        A_mod3_eq1_of_all11 hm3_2 (by have := hall11 p hp_mem; omega) (by have := hall11 q hq_mem; omega) hbal
      have ⟨hA24, hmA48⟩ := mod48_branch_of_mod16_mod3 hmA16 hA3_1
      have hnot3_L : ¬ (3 ∣ L) :=
        not_prime_dvd_finset_lcm Nat.prime_three m.primeFactors (fun r => (r - 1) / 2) fun r hr => by
          have := hall11 r (hm_pf_sub hr)
          omega
      have hdiv4 := L_sum_divisors_ge_four_k hn0 hL0 hnot3_L hp_mem hq_mem hpq hm_pf_eq hall11 rfl hsum
      have hk12Q : (12 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk12
      have hdiv_num : (23999 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by linarith only [hdiv4, h2p_lt, hk12Q]
      have hLcard : 2000000000 ≤ L.primeFactors.card := L_card_ge_2B_H4 hL0 hnot2_L hnot3_L hdiv_num
      have hten_L : 10 ^ L.primeFactors.card < L := ten_pow_card_lt_L_odd hL0 hnot2_L (by omega)
      have hcard_big : 10 ^ 2600000000 ≤ n.primeFactors.card := card_ge_2600M_H4 hn0 hk12 hall11 hsum
      exact h4 n hcomp hsqf hodd hn3 hn12 hcard8 hcard_big hall11 hpdiv hnorm
        ⟨k, p, q, m, D, A, L, hk12, hk8, hsum24, hcard3, hsum,
          hp_mem, hq_mem, hpq, hmax, rfl, rfl, rfl, rfl,
          hbal, hDA, hm12, hA24, h4p, h4q, h16, hmA48, hcop_Am, hcop_m2L,
          hm_lt_Ap, hAp_lt_2m, h2m_lt_Aq, hhyp, hq1_dvd, hp1_dvd,
          h2q_lt_m, h8p_lt_3A2, h8m_lt_3A3, h32n_lt_A8, hdiff_bound,
          h2L_dvd, hnot2_L, hnot3_L, hdisc, hten_n, hten_L, hdiv4, hLcard⟩
    · -- Branch H3: 12 ≤ k, ∃ r ∈ P, r % 12 = 7
      have hex7 : ∃ r ∈ n.primeFactors, r % 12 = 7 := by
        push Not at hall11
        obtain ⟨r, hr, hne11⟩ := hall11
        have hpr := Nat.prime_of_mem_primeFactors hr
        have hdvd := Nat.dvd_of_mem_primeFactors hr
        have hne3 : r ≠ 3 := fun h3 => hn3 (h3 ▸ hdvd)
        have h3nd : ¬ (3 ∣ r) := fun h3 => hne3 ((hpr.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm
        have h4 := (hpf r hr).2
        exact ⟨r, hr, by omega⟩
      obtain ⟨r0, hr0_mem, hr0_12⟩ := hex7
      have hn3_1 : n % 3 = 1 :=
        mod3_eq1_of_dvd_sub1 hn0 (Nat.dvd_of_mem_primeFactors hr0_mem) hr0_12 (hpdiv r0 hr0_mem)
      have hn12 : n % 12 = 7 := mod12_of_mod3_mod4 hn4 hn3_1
      have hk12Q : (12 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk12
      have hdiv_num : (17999 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by linarith only [hdiv3, h2p_lt, hk12Q]
      have hLcard : 7500000 ≤ L.primeFactors.card := L_card_ge_7500k_H3 hL0 hnot2_L hdiv_num
      have hten_L : 10 ^ L.primeFactors.card < L := ten_pow_card_lt_L_odd hL0 hnot2_L (by omega)
      have hcard_big : 10 ^ 55000 ≤ n.primeFactors.card := card_ge_55000_H3 hn0 hn3 hk12 hpf hsum
      exact h3 n hcomp hsqf hodd hn3 hn12 hcard8 hcard_big hpf ⟨r0, hr0_mem, hr0_12⟩ hpdiv hnorm
        ⟨k, p, q, m, D, A, L, hk12, hk8, hsum24, hsum,
          hp_mem, hq_mem, hpq, hmax, rfl, rfl, rfl, rfl,
          hbal, hDA, hm4, hA8, hA3, h4p, h4q, h16, hmA16, hcop_Am, hcop_m2L,
          hm_lt_Ap, hAp_lt_2m, h2m_lt_Aq, hhyp, hq1_dvd, hp1_dvd,
          h2q_lt_m, h8p_lt_3A2, h8m_lt_3A3, h32n_lt_A8, hdiff_bound,
          h2L_dvd, hnot2_L, hdisc, hten_n, hten_L, hdiv3, hLcard⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1.H2]
  intro n hcomp hsqf hodd hn3 hn4 hcard8 hcard5m hpf hpdiv hnorm ⟨k, hk4, hk8, hsum24, hsum⟩
  exact main_core h1 h2 h3 h4 hcomp hsqf hodd hn3 hn4 hcard8 hcard5m hpf hpdiv hnorm hk4 hk8 hsum24 hsum

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1

