import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R2

-- Step AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R1.H1.R2.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R1.H1.R2
-- Credit: @harry-bob

open scoped BigOperators

/-- For odd `m`, every `m / r` with `r` a prime factor is odd, so the sum of the `m / r` has the
parity of the number of prime factors. -/
lemma oma_card_even_of_sum_even (m : ℕ) (hodd : Odd m)
    (hD : (∑ r ∈ m.primeFactors, m / r) % 2 = 0) : m.primeFactors.card % 2 = 0 := by
  have h : ∀ r ∈ m.primeFactors, m / r % 2 = 1 := by
    intro r hr
    have hm : m = r * (m / r) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hr)).symm
    rcases Nat.even_or_odd (m / r) with he | ho
    · exfalso
      have hev : Even m := by rw [hm]; exact he.mul_left r
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    · exact Nat.odd_iff.mp ho
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h] at hD
  simpa [Finset.sum_const, smul_eq_mul] using hD

/-- If `3 ∣ m`, every other prime factor is `2 mod 3` and their number is even, then
`∑ m / r = m / 3 = 2 ^ (k - 1) = 2 (mod 3)`. -/
lemma oma_sum_div_mod_three (m : ℕ) (hm : m ≠ 0) (hsq : Squarefree m) (h3 : 3 ∣ m)
    (hr : ∀ r ∈ m.primeFactors, r = 3 ∨ r % 3 = 2) (hk : m.primeFactors.card % 2 = 0) :
    (∑ r ∈ m.primeFactors, m / r) % 3 = 2 := by
  have h3mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm⟩
  rw [← Finset.add_sum_erase _ _ h3mem]
  have hzero : ∀ r ∈ m.primeFactors.erase 3, m / r % 3 = 0 := by
    intro r hr'
    obtain ⟨hne, hrmem⟩ := Finset.mem_erase.mp hr'
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrmem
    have hdvd : 3 ∣ r * (m / r) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hrmem)]; exact h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdvd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h).symm hne
    · exact Nat.mod_eq_zero_of_dvd h
  have hsum0 : (∑ r ∈ m.primeFactors.erase 3, m / r) % 3 = 0 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl hzero]; simp
  have hprod : 3 * ∏ r ∈ m.primeFactors.erase 3, r = m :=
    (Finset.mul_prod_erase m.primeFactors (fun r : ℕ => r) h3mem).trans
      (Nat.prod_primeFactors_of_squarefree hsq)
  have hdiv : m / 3 = ∏ r ∈ m.primeFactors.erase 3, r := by omega
  have hpmod : (∏ r ∈ m.primeFactors.erase 3, r) % 3 = 2 ^ (m.primeFactors.card - 1) % 3 := by
    have h2 : ∀ r ∈ m.primeFactors.erase 3, r % 3 = 2 := by
      intro r hr'
      obtain ⟨hne, hrmem⟩ := Finset.mem_erase.mp hr'
      rcases hr r hrmem with h | h
      · exact absurd h hne
      · exact h
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl h2, Finset.prod_const,
      Finset.card_erase_of_mem h3mem]
  have hcard : 1 ≤ m.primeFactors.card := Finset.card_pos.mpr ⟨3, h3mem⟩
  obtain ⟨j, hj⟩ : ∃ j, m.primeFactors.card - 1 = 2 * j + 1 :=
    ⟨(m.primeFactors.card - 2) / 2, by omega⟩
  have h2pow : 2 ^ (m.primeFactors.card - 1) % 3 = 2 := by
    rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [Nat.add_mod, hdiv, hsum0, hpmod, h2pow]

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R2.H1 := by
  intro m hm1 hodd hsq D hDm g hg13 hg4 hgcop d hd0 hdvd e hde hgd hge p q hp hq hpq hqm hrp
    hqd hpe _ M _ _ _ _ _ _ _ _ h3 _ _ hr3
  have hD_def : D = ∑ r ∈ m.primeFactors, m / r := rfl
  have hg_def : g = m - D := rfl
  have he_def : e = (m * m - g) / d := rfl
  have hp_def : p = (m + d) / g := rfl
  have hq_def : q = (m + e) / g := rfl
  clear_value M q p e g D
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hD2 : D % 2 = 0 := by omega
  have hk : m.primeFactors.card % 2 = 0 :=
    oma_card_even_of_sum_even m hodd (hD_def ▸ hD2)
  have hD3 : D % 3 = 2 := hD_def ▸ oma_sum_div_mod_three m (by omega) hsq h3 hr3 hk
  have hm3 : m % 3 = 0 := by omega
  have hg3 : g % 3 = 1 := by omega
  -- the three product identities
  have hde_eq : d * e = m * m - g := by rw [he_def]; exact Nat.mul_div_cancel' hdvd
  have hgp : g * p = m + d := by rw [hp_def]; exact Nat.mul_div_cancel' hgd
  have hgq : g * q = m + e := by rw [hq_def]; exact Nat.mul_div_cancel' hge
  have hmm3 : m * m % 3 = 0 := by rw [Nat.mul_mod, hm3]
  have hgm : g ≤ m * m := le_trans (by omega : g ≤ m) (Nat.le_mul_self m)
  have hde3 : d * e % 3 = 2 := by omega
  have hgp3 : g * p % 3 = p % 3 := by rw [Nat.mul_mod, hg3, one_mul, Nat.mod_mod]
  have hgq3 : g * q % 3 = q % 3 := by rw [Nat.mul_mod, hg3, one_mul, Nat.mod_mod]
  have hd3 : d % 3 = p % 3 := by omega
  have he3 : e % 3 = q % 3 := by omega
  -- p and q are primes above 3
  have h3mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, by omega⟩
  have hp3lt : 3 < p := hrp 3 h3mem
  have hp0 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hq0 : q % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmul := Nat.mul_mod d e 3
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp1 | hp2
  · have h3e : 3 ∣ e := dvd_trans (by omega : 3 ∣ p - 1) hpe
    omega
  · rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with hq1 | hq2
    · have h3d : 3 ∣ d := dvd_trans (by omega : 3 ∣ q - 1) hqd
      omega
    · rw [hd3, he3, hp2, hq2] at hmul
      omega
