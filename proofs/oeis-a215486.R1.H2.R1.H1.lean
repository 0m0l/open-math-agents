import OMAReductions.R_oeis_a215486_R1_H2_R1

-- Step oeis-a215486.R1.H2.R1.H1
-- Credit: @Cameron-Lyons

private lemma totient_prod_squarefree {n : ℕ} (hsq : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have htot : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hpr
      have haP : a.Prime := hpr a (Finset.mem_insert_self a s)
      have hsP : ∀ p ∈ s, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes haP (hsP p hp)).mpr hne
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
        Nat.totient_prime haP, ih hsP]
  conv_lhs => rw [← hprod]
  exact htot n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma two_primes_absurd {p q : ℕ}
    (hp3 : 3 ≤ p) (hpq : p < q) :
    (p * q - 1) % ((p - 1) * (q - 1)) ≠ 0 := by
  intro hmod
  have hdvd : (p - 1) * (q - 1) ∣ p * q - 1 := Nat.dvd_of_mod_eq_zero hmod
  have hpq1 : 1 ≤ p * q := by nlinarith
  have h1 : (p - 1) * (q - 1) < p * q - 1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, hpq1]
    nlinarith
  have h2 : p * q - 1 < 2 * ((p - 1) * (q - 1)) := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, hpq1]
    nlinarith
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 < k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  omega

private lemma three_primes_absurd {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpo : Odd p) (hqo : Odd q) (hro : Odd r)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) :
    (p * q * r - 1) % ((p - 1) * (q - 1) * (r - 1)) ≠ 0 := by
  intro hmod
  have hdvd : (p - 1) * (q - 1) * (r - 1) ∣ p * q * r - 1 := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨k, hk⟩ := hdvd
  have hq5 : 5 ≤ q := by
    obtain ⟨a, ha⟩ := hpo; obtain ⟨b, hb⟩ := hqo; omega
  have hr7 : 7 ≤ r := by
    obtain ⟨a, ha⟩ := hqo; obtain ⟨b, hb⟩ := hro; omega
  have hpqr1 : 1 ≤ p * q * r := by
    have : 1 ≤ p * q := by nlinarith
    nlinarith
  have hphi_pos : 0 < (p - 1) * (q - 1) * (r - 1) := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hk_gt1 : 1 < k := by
    have hlt : (p - 1) * (q - 1) * (r - 1) < p * q * r - 1 := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega, hpqr1]
      nlinarith
    nlinarith
  have hk_lt3 : k < 3 := by
    have h1 : 2 * p ≤ 3 * (p - 1) := by omega
    have h2 : 4 * q ≤ 5 * (q - 1) := by omega
    have h3 : 6 * r ≤ 7 * (r - 1) := by omega
    have h12 : 8 * (p * q) ≤ 15 * ((p - 1) * (q - 1)) := by
      have := Nat.mul_le_mul h1 h2; linarith
    have h123 : 48 * (p * q * r) ≤ 105 * ((p - 1) * (q - 1) * (r - 1)) := by
      have := Nat.mul_le_mul h12 h3; linarith
    have : p * q * r - 1 < 3 * ((p - 1) * (q - 1) * (r - 1)) := by omega
    nlinarith
  have hk2 : k = 2 := by omega
  subst hk2
  have hlt2 : 2 * ((p - 1) * (q - 1) * (r - 1)) < p * q * r := by omega
  by_cases hp5 : 5 ≤ p
  · have hq7 : 7 ≤ q := by
      obtain ⟨a, ha⟩ := hpo; obtain ⟨b, hb⟩ := hqo; omega
    have hr11 : 11 ≤ r := by
      have hne9 : r ≠ 9 := by intro h; subst h; exact absurd hr (by decide)
      obtain ⟨a, ha⟩ := hqo; obtain ⟨b, hb⟩ := hro; omega
    have h1 : 4 * p ≤ 5 * (p - 1) := by omega
    have h2 : 6 * q ≤ 7 * (q - 1) := by omega
    have h3 : 10 * r ≤ 11 * (r - 1) := by omega
    have h12 : 24 * (p * q) ≤ 35 * ((p - 1) * (q - 1)) := by
      have := Nat.mul_le_mul h1 h2; linarith
    have h123 : 240 * (p * q * r) ≤ 385 * ((p - 1) * (q - 1) * (r - 1)) := by
      have := Nat.mul_le_mul h12 h3; linarith
    omega
  · have hp_eq3 : p = 3 := by
      obtain ⟨a, ha⟩ := hpo; omega
    subst hp_eq3
    by_cases hq7 : 7 ≤ q
    · have hr11 : 11 ≤ r := by
        have hne9 : r ≠ 9 := by intro h; subst h; exact absurd hr (by decide)
        obtain ⟨a, ha⟩ := hqo; obtain ⟨b, hb⟩ := hro; omega
      have h2 : 6 * q ≤ 7 * (q - 1) := by omega
      have h3 : 10 * r ≤ 11 * (r - 1) := by omega
      have h23 : 60 * (q * r) ≤ 77 * ((q - 1) * (r - 1)) := by
        have := Nat.mul_le_mul h2 h3; linarith
      have hlt2' : 4 * ((q - 1) * (r - 1)) < 3 * (q * r) := by
        linarith
      omega
    · have hq_eq5 : q = 5 := by
        obtain ⟨a, ha⟩ := hqo; omega
      subst hq_eq5
      have hr15 : r = 15 := by omega
      subst hr15
      exact absurd hr (by decide)

theorem OMA.solution : OMA.R_oeis_a215486_R1_H2_R1.H1 := by
  intro n hn3 hodd hnp hsq hcard
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have htot : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := totient_prod_squarefree hsq
  have hmem_odd : ∀ p ∈ n.primeFactors, Odd p ∧ 3 ≤ p ∧ p.Prime := by
    intro p hp
    have hP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := hodd.of_dvd_nat hdvd
    have hp2 : 2 ≤ p := hP.two_le
    have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; omega
    exact ⟨hp_odd, hp3, hP⟩
  have hcard_ge2 : 2 ≤ n.primeFactors.card := by
    by_contra! hlt
    have h01 : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
    rcases h01 with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0] at hprod
      simp at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      have hp_mem : p ∈ n.primeFactors := by rw [hp]; simp
      have hP : p.Prime := (hmem_odd p hp_mem).2.2
      rw [hp, Finset.prod_singleton] at hprod
      exact hnp (hprod ▸ hP)
  have h23 : n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 := by omega
  rcases h23 with hc2 | hc3
  · obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hc2
    have ha := hmem_odd a (by rw [hset]; simp)
    have hb := hmem_odd b (by rw [hset]; simp)
    rw [hset, Finset.prod_pair hab] at hprod htot
    rw [htot, ← hprod]
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact two_primes_absurd ha.2.1 hlt
    · rw [mul_comm a b, mul_comm (a - 1) (b - 1)]
      exact two_primes_absurd hb.2.1 hlt
  · obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hc3
    have ha := hmem_odd a (by rw [hset]; simp)
    have hb := hmem_odd b (by rw [hset]; simp)
    have hc := hmem_odd c (by rw [hset]; simp)
    have ha_not : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
    rw [hset, Finset.prod_insert ha_not, Finset.prod_pair hbc] at hprod htot
    rw [htot, ← hprod]
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
    · rw [← mul_assoc a b c, ← mul_assoc (a - 1) (b - 1) (c - 1)]
      exact three_primes_absurd ha.2.2 hb.2.2 hc.2.2 ha.1 hb.1 hc.1 ha.2.1 h1 h3
    · rw [show a * (b * c) = a * c * b by ring,
          show (a - 1) * ((b - 1) * (c - 1)) = (a - 1) * (c - 1) * (b - 1) by ring]
      exact three_primes_absurd ha.2.2 hc.2.2 hb.2.2 ha.1 hc.1 hb.1 ha.2.1 h2 h3
    · omega
    · rw [show a * (b * c) = c * a * b by ring,
          show (a - 1) * ((b - 1) * (c - 1)) = (c - 1) * (a - 1) * (b - 1) by ring]
      exact three_primes_absurd hc.2.2 ha.2.2 hb.2.2 hc.1 ha.1 hb.1 hc.2.1 h2 h1
    · rw [show a * (b * c) = b * a * c by ring,
          show (a - 1) * ((b - 1) * (c - 1)) = (b - 1) * (a - 1) * (c - 1) by ring]
      exact three_primes_absurd hb.2.2 ha.2.2 hc.2.2 hb.1 ha.1 hc.1 hb.2.1 h1 h2
    · omega
    · rw [show a * (b * c) = b * c * a by ring,
          show (a - 1) * ((b - 1) * (c - 1)) = (b - 1) * (c - 1) * (a - 1) by ring]
      exact three_primes_absurd hb.2.2 hc.2.2 ha.2.2 hb.1 hc.1 ha.1 hb.2.1 h3 h2
    · rw [show a * (b * c) = c * b * a by ring,
          show (a - 1) * ((b - 1) * (c - 1)) = (c - 1) * (b - 1) * (a - 1) by ring]
      exact three_primes_absurd hc.2.2 hb.2.2 ha.2.2 hc.1 hb.1 ha.1 hc.2.1 h3 h1
