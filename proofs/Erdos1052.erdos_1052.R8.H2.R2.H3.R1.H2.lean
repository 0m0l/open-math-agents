import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R2_H3_R1

/-!
# Proof of Erdos1052.erdos_1052.R8.H2.R2.H3.R1.H2

For any positive integer `n` satisfying `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`
with `4 ≤ padicValNat 2 n`:
1. `2 ^ a + 1` is odd and divides `2 * n`, hence divides `n / 2 ^ a`.
2. Neither `a = 4` nor `a = 5` is possible: comparing the 2-adic valuation budget
   `∑_{p odd | n} v_2(1 + p ^ e_p) = a + 1` with the rational abundancy product
   `∏_{p odd | n} (1 + 1 / p ^ e_p) = 2 ^ (a + 1) / (2 ^ a + 1)` eliminates both cases.
-/

open scoped Classical

private def fac (n p : ℕ) : ℚ := 1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)

private lemma fac_ge_one (n p : ℕ) : (1 : ℚ) ≤ fac n p := by
  simp only [fac]
  linarith [show (0 : ℚ) ≤ 1 / ((p ^ n.factorization p : ℕ) : ℚ) by positivity]

private lemma fac_le_of_le {n p m : ℕ} (hm : 0 < m) (hpm : m ≤ p ^ n.factorization p) :
    fac n p ≤ 1 + 1 / (m : ℚ) := by
  simp only [fac]
  have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hle_q : (m : ℚ) ≤ ((p ^ n.factorization p : ℕ) : ℚ) := by exact_mod_cast hpm
  have := one_div_le_one_div_of_le hm_q hle_q
  linarith

private lemma fac_le_prime {n p m : ℕ} (hp : p ∈ n.primeFactors) (hm : 0 < m) (hpm : m ≤ p) :
    fac n p ≤ 1 + 1 / (m : ℚ) := by
  have he : 1 ≤ n.factorization p := by
    have hne : n.factorization p ≠ 0 := by simpa [← Nat.support_factorization] using hp
    omega
  apply fac_le_of_le hm
  calc m ≤ p := hpm
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos he

private lemma fac_le_sq {n p : ℕ} (hp : p ∈ n.primeFactors) (he : 2 ≤ n.factorization p) :
    fac n p ≤ 1 + 1 / ((p ^ 2 : ℕ) : ℚ) := by
  apply fac_le_of_le (pow_pos (Nat.mem_primeFactors.mp hp).1.pos 2)
  exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos he

private lemma prod_fac_le_pow {n : ℕ} {S : Finset ℕ} {c : ℚ} (hc : 1 ≤ c)
    (hle : ∀ p ∈ S, fac n p ≤ c) {k : ℕ} (hk : S.card ≤ k) :
    ∏ p ∈ S, fac n p ≤ c ^ k := by
  have h1 : ∏ p ∈ S, fac n p ≤ ∏ _p ∈ S, c :=
    Finset.prod_le_prod (fun p _ => by linarith [fac_ge_one n p]) hle
  rw [Finset.prod_const] at h1
  exact h1.trans (pow_le_pow_right₀ hc hk)

private lemma prime_ge_of_not_small {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  have := hp.two_le
  have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  omega

private lemma prime_ge_seven {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  have := prime_ge_of_not_small hp h2 h3
  have h6 : p ≠ 6 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  omega

private lemma prime_ge_eleven {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) :
    11 ≤ p := by
  have := prime_ge_seven hp h2 h3 h5
  have h8 : p ≠ 8 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  have h9 : p ≠ 9 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  have h10 : p ≠ 10 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  omega

private lemma prime_ge_thirteen {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h7 : p ≠ 7) (h11 : p ≠ 11) : 13 ≤ p := by
  have := prime_ge_eleven hp h2 h3 h5 h7
  have h12 : p ≠ 12 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  omega

private lemma v2_one_add_odd_pow_ge_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (1 + p ^ e).factorization 2 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hdvd : 2 ∣ 1 + p ^ e := by
    have : Odd (p ^ e) := hodd.pow
    rcases this with ⟨k, hk⟩
    omega
  have hne : 1 + p ^ e ≠ 0 := by omega
  have hpos : 0 < (1 + p ^ e).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hne hdvd
  omega

private lemma v2_four : (4 : ℕ).factorization 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same]

private lemma v2_eight : (8 : ℕ).factorization 2 = 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same]

private lemma v2_twelve : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]

private lemma prod_fac_v2_budget_two_lt {n : ℕ} {R : Finset ℕ}
    (hRsub : R ⊆ n.primeFactors)
    (hR2 : ∀ p ∈ R, p ≠ 2) (hR3 : ∀ p ∈ R, p ≠ 3)
    (hv2 : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 ≤ 2) :
    ∏ p ∈ R, fac n p < 4 / 3 := by
  have hcard : R.card ≤ 2 := by
    have h1 : R.card = ∑ _p ∈ R, 1 := by simp
    have h2 : ∑ _p ∈ R, 1 ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum fun p hp => v2_one_add_odd_pow_ge_one (Nat.mem_primeFactors.mp (hRsub hp)).1 (hR2 p hp)
    omega
  have hnot71 : 7 ∈ R → 2 ≤ n.factorization 7 := by
    intro h7
    have he1 : 1 ≤ n.factorization 7 := by
      have : n.factorization 7 ≠ 0 := by simpa [← Nat.support_factorization] using hRsub h7
      omega
    by_contra hlt
    have heq : n.factorization 7 = 1 := by omega
    have hv7 : (1 + 7 ^ n.factorization 7).factorization 2 = 3 := by
      rw [heq]; exact v2_eight
    have hle := Finset.single_le_sum (f := fun p => (1 + p ^ n.factorization p).factorization 2)
      (fun _ _ => Nat.zero_le _) h7
    omega
  have hnot5_bound : ∀ p ∈ R, p ≠ 5 → fac n p ≤ 12 / 11 := by
    intro p hp hp5
    have hp_prime := (Nat.mem_primeFactors.mp (hRsub hp)).1
    by_cases hp7 : p = 7
    · subst hp7
      have hsq := fac_le_sq (hRsub hp) (hnot71 hp)
      norm_num at hsq; linarith
    · have h11 := prime_ge_eleven hp_prime (hR2 p hp) (hR3 p hp) hp5 hp7
      have := fac_le_prime (hRsub hp) (by omega) h11
      norm_num at this; linarith
  by_cases h5 : 5 ∈ R
  · rw [← Finset.mul_prod_erase R (fac n) h5]
    have hf5 : fac n 5 ≤ 6 / 5 := by
      have := fac_le_prime (hRsub h5) (by omega) (le_refl 5)
      norm_num at this; linarith
    have hrest : ∏ p ∈ R.erase 5, fac n p ≤ (12 / 11 : ℚ) ^ 1 := by
      apply prod_fac_le_pow (by norm_num)
      · intro p hp
        exact hnot5_bound p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      · rw [Finset.card_erase_of_mem h5]; omega
    have hpos : (0 : ℚ) ≤ ∏ p ∈ R.erase 5, fac n p :=
      Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
    have hmul : fac n 5 * ∏ p ∈ R.erase 5, fac n p ≤ (6 / 5) * (12 / 11 : ℚ) ^ 1 :=
      mul_le_mul hf5 hrest hpos (by norm_num)
    norm_num at hmul; linarith
  · have hrest : ∏ p ∈ R, fac n p ≤ (12 / 11 : ℚ) ^ 2 :=
      prod_fac_le_pow (by norm_num) (fun p hp => hnot5_bound p hp (fun h => h5 (h ▸ hp))) hcard
    norm_num at hrest; linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H3_R1.H2 := by
  intro n ⟨hn_pos, hprod⟩ ha4
  set a : ℕ := padicValNat 2 n
  have ha_eq : n.factorization 2 = a := by
    rw [Nat.factorization_def n Nat.prime_two]
  have h2_mem : 2 ∈ n.primeFactors := by
    have : n.factorization 2 ≠ 0 := by omega
    simpa [← Nat.support_factorization] using this
  have hdvd_2a : 2 ^ a ∣ n := by
    rw [← ha_eq]; exact Nat.ordProj_dvd n 2
  have hdvd_target : 2 ^ a + 1 ∣ n / 2 ^ a := by
    have hfac_dvd : 1 + 2 ^ a ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2_mem,
        ha_eq]
      exact dvd_mul_right _ _
    have h2n_eq : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
      have h1 := Nat.mul_div_cancel' hdvd_2a
      calc 2 * n = 2 * (2 ^ a * (n / 2 ^ a)) := by rw [h1]
        _ = 2 ^ (a + 1) * (n / 2 ^ a) := by ring
    rw [h2n_eq] at hfac_dvd
    have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right]
      have heven : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
      rcases heven with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    rw [add_comm] at hfac_dvd hcop
    exact hcop.dvd_of_dvd_mul_left hfac_dvd
  refine ⟨?_, hdvd_target⟩
  -- Eliminate a = 4 and a = 5
  by_contra hlt6
  push Not at hlt6
  let O := n.primeFactors.erase 2
  have hO_sub : O ⊆ n.primeFactors := Finset.erase_subset 2 _
  have hO_ne2 : ∀ p ∈ O, p ≠ 2 := fun p hp => (Finset.mem_erase.mp hp).1
  -- 2-adic valuation budget on O
  have hv2_total : ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 = a + 1 := by
    have hprod_ne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
    have h1 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        (2 * n).factorization 2 := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_prod hprod_ne, Finsupp.finset_sum_apply,
      ← Finset.add_sum_erase _ _ h2_mem, ha_eq] at h1
    have h2a_odd : (1 + 2 ^ a).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
      rcases this with ⟨k, hk⟩; omega
    have h2n_val : (2 * n).factorization 2 = a + 1 := by
      rw [Nat.factorization_mul two_ne_zero hn_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, ha_eq]
      omega
    rw [h2a_odd, zero_add, h2n_val] at h1
    exact h1
  -- Rational product identity on O
  have hO_prod : ∏ p ∈ O, fac n p = ((2 ^ (a + 1) : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ) := by
    have hall : ∏ p ∈ n.primeFactors, fac n p = 2 := by
      have hfrac : ∏ p ∈ n.primeFactors, fac n p =
          (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) /
          (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by
        rw [← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        simp only [fac]
        have hp_pos : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
          exact_mod_cast pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
        push_cast; field_simp [hp_pos.ne']; ring
      rw [hfrac]
      have hnum : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
        have : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) = 2 * n := hprod
        exact_mod_cast this
      have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
        have : (∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) = n :=
          Nat.prod_factorization_pow_eq_self hn_pos.ne'
        exact_mod_cast this
      rw [hnum, hden]
      have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      field_simp [hnq]
    rw [← Finset.mul_prod_erase n.primeFactors (fac n) h2_mem] at hall
    have hf2 : fac n 2 = ((2 ^ a + 1 : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ) := by
      simp only [fac, ha_eq]
      have h2p : (0 : ℚ) < ((2 ^ a : ℕ) : ℚ) := by positivity
      push_cast; field_simp [h2p.ne']
    rw [hf2] at hall
    have h2a_pos : (0 : ℚ) < ((2 ^ a : ℕ) : ℚ) := by positivity
    have h2a1_pos : (0 : ℚ) < ((2 ^ a + 1 : ℕ) : ℚ) := by positivity
    push_cast at hall ⊢
    field_simp [h2a_pos.ne', h2a1_pos.ne'] at hall ⊢
    change (2 ^ a + 1) * ∏ p ∈ O, fac n p = 2 ^ a * 2 at hall
    rw [pow_succ]; linarith
  have ha_cases : a = 4 ∨ a = 5 := by omega
  rcases ha_cases with ha4_eq | ha5_eq
  · -- Case a = 4: 17 | n
    have h17_dvd : 17 ∣ n := by
      have h1 : 17 ∣ n / 2 ^ a := by
        have h17eq : 2 ^ a + 1 = 17 := by rw [ha4_eq]; norm_num
        rwa [← h17eq]
      exact h1.trans (Nat.div_dvd_of_dvd hdvd_2a)
    have h17_mem : 17 ∈ O :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h17_dvd, hn_pos.ne'⟩⟩
    let R := O.erase 17
    have hR_sub : R ⊆ n.primeFactors := (Finset.erase_subset _ _).trans hO_sub
    have hR_ne2 : ∀ p ∈ R, p ≠ 2 := fun p hp => hO_ne2 p (Finset.mem_of_mem_erase hp)
    have hR_v2 : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 ≤ 4 := by
      have h1 := hv2_total
      rw [← Finset.add_sum_erase O _ h17_mem] at h1
      change (1 + 17 ^ n.factorization 17).factorization 2 +
        ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 = a + 1 at h1
      have hv17 := v2_one_add_odd_pow_ge_one (p := 17) (e := n.factorization 17) (by decide) (by decide)
      omega
    have hR_card : R.card ≤ 4 := by
      have h1 : R.card = ∑ _p ∈ R, 1 := by simp
      have h2 : ∑ _p ∈ R, 1 ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun p hp => v2_one_add_odd_pow_ge_one (Nat.mem_primeFactors.mp (hR_sub hp)).1 (hR_ne2 p hp)
      omega
    have hR_prod_ge : (16 / 9 : ℚ) ≤ ∏ p ∈ R, fac n p := by
      have h1 := hO_prod
      rw [ha4_eq, ← Finset.mul_prod_erase O (fac n) h17_mem] at h1
      have hf17 : fac n 17 ≤ 18 / 17 := by
        have := fac_le_prime (hO_sub h17_mem) (by omega) (le_refl 17)
        norm_num at this; linarith
      have hRpos : (0 : ℚ) ≤ ∏ p ∈ R, fac n p :=
        Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
      norm_num at h1
      nlinarith
    by_cases h3 : 3 ∈ R
    · by_cases he3 : n.factorization 3 = 1
      · -- e_3 = 1
        let R' := R.erase 3
        have hR'_v2 : ∑ p ∈ R', (1 + p ^ n.factorization p).factorization 2 ≤ 2 := by
          have h1 := hR_v2
          rw [← Finset.add_sum_erase R _ h3] at h1
          change (1 + 3 ^ n.factorization 3).factorization 2 +
            ∑ p ∈ R', (1 + p ^ n.factorization p).factorization 2 ≤ 4 at h1
          have hv3 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
            rw [he3]; exact v2_four
          omega
        have hR'_lt : ∏ p ∈ R', fac n p < 4 / 3 :=
          prod_fac_v2_budget_two_lt ((Finset.erase_subset _ _).trans hR_sub)
            (fun p hp => hR_ne2 p (Finset.mem_of_mem_erase hp))
            (fun p hp => (Finset.mem_erase.mp hp).1) hR'_v2
        have h3fac : fac n 3 = 4 / 3 := by simp [fac, he3]; norm_num
        rw [← Finset.mul_prod_erase R (fac n) h3, h3fac] at hR_prod_ge
        linarith
      · -- e_3 >= 2
        have he3_ge2 : 2 ≤ n.factorization 3 := by
          have : n.factorization 3 ≠ 0 := by simpa [← Nat.support_factorization] using hR_sub h3
          omega
        let R' := R.erase 3
        have h3fac : fac n 3 ≤ 10 / 9 := by
          have := fac_le_sq (hR_sub h3) he3_ge2; norm_num at this; linarith
        have hR'_prod : (8 / 5 : ℚ) ≤ ∏ p ∈ R', fac n p := by
          rw [← Finset.mul_prod_erase R (fac n) h3] at hR_prod_ge
          have hpos : (0 : ℚ) ≤ ∏ p ∈ R', fac n p :=
            Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
          nlinarith
        have hR'_card : R'.card ≤ 3 := by rw [Finset.card_erase_of_mem h3]; omega
        by_cases h5 : 5 ∈ R'
        · rw [← Finset.mul_prod_erase R' (fac n) h5] at hR'_prod
          have hf5 : fac n 5 ≤ 6 / 5 := by
            have := fac_le_prime ((Finset.erase_subset _ _).trans hR_sub h5) (by omega) (le_refl 5)
            norm_num at this; linarith
          have hrest : ∏ p ∈ R'.erase 5, fac n p ≤ (8 / 7 : ℚ) ^ 2 := by
            apply prod_fac_le_pow (by norm_num)
            · intro p hp
              have hpR' := Finset.mem_of_mem_erase hp
              have h7 := prime_ge_seven (Nat.mem_primeFactors.mp (hR_sub (Finset.mem_of_mem_erase hpR'))).1
                (hR_ne2 p (Finset.mem_of_mem_erase hpR')) (Finset.ne_of_mem_erase hpR') (Finset.ne_of_mem_erase hp)
              have := fac_le_prime (hR_sub (Finset.mem_of_mem_erase hpR')) (by omega) h7
              norm_num at this; linarith
            · rw [Finset.card_erase_of_mem h5]; omega
          have hpos : (0 : ℚ) ≤ ∏ p ∈ R'.erase 5, fac n p :=
            Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
          norm_num at hrest; nlinarith
        · have hrest : ∏ p ∈ R', fac n p ≤ (8 / 7 : ℚ) ^ 3 := by
            apply prod_fac_le_pow (by norm_num)
            · intro p hp
              have h7 := prime_ge_seven (Nat.mem_primeFactors.mp (hR_sub (Finset.mem_of_mem_erase hp))).1
                (hR_ne2 p (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp) (fun h => h5 (h ▸ hp))
              have := fac_le_prime (hR_sub (Finset.mem_of_mem_erase hp)) (by omega) h7
              norm_num at this; linarith
            · exact hR'_card
          norm_num at hrest; linarith
    · -- 3 not in R
      by_cases h5 : 5 ∈ R
      · rw [← Finset.mul_prod_erase R (fac n) h5] at hR_prod_ge
        have hf5 : fac n 5 ≤ 6 / 5 := by
          have := fac_le_prime (hR_sub h5) (by omega) (le_refl 5); norm_num at this; linarith
        let R5 := R.erase 5
        have hR5_prod : (40 / 27 : ℚ) ≤ ∏ p ∈ R5, fac n p := by
          have hpos : (0 : ℚ) ≤ ∏ p ∈ R5, fac n p :=
            Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
          nlinarith
        have hR5_card : R5.card ≤ 3 := by rw [Finset.card_erase_of_mem h5]; omega
        by_cases h7 : 7 ∈ R5
        · rw [← Finset.mul_prod_erase R5 (fac n) h7] at hR5_prod
          have hf7 : fac n 7 ≤ 8 / 7 := by
            have := fac_le_prime (hR_sub (Finset.mem_of_mem_erase h7)) (by omega) (le_refl 7)
            norm_num at this; linarith
          have hrest : ∏ p ∈ R5.erase 7, fac n p ≤ (12 / 11 : ℚ) ^ 2 := by
            apply prod_fac_le_pow (by norm_num)
            · intro p hp
              have hpR5 := Finset.mem_of_mem_erase hp
              have hpR := Finset.mem_of_mem_erase hpR5
              have h11 := prime_ge_eleven (Nat.mem_primeFactors.mp (hR_sub hpR)).1
                (hR_ne2 p hpR) (fun h => h3 (h ▸ hpR)) (Finset.ne_of_mem_erase hpR5) (Finset.ne_of_mem_erase hp)
              have := fac_le_prime (hR_sub hpR) (by omega) h11
              norm_num at this; linarith
            · rw [Finset.card_erase_of_mem h7]; omega
          have hpos : (0 : ℚ) ≤ ∏ p ∈ R5.erase 7, fac n p :=
            Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
          norm_num at hrest; nlinarith
        · have hrest : ∏ p ∈ R5, fac n p ≤ (12 / 11 : ℚ) ^ 3 := by
            apply prod_fac_le_pow (by norm_num)
            · intro p hp
              have hpR := Finset.mem_of_mem_erase hp
              have h11 := prime_ge_eleven (Nat.mem_primeFactors.mp (hR_sub hpR)).1
                (hR_ne2 p hpR) (fun h => h3 (h ▸ hpR)) (Finset.ne_of_mem_erase hp) (fun h => h7 (h ▸ hp))
              have := fac_le_prime (hR_sub hpR) (by omega) h11
              norm_num at this; linarith
            · exact hR5_card
          norm_num at hrest; linarith
      · have hrest : ∏ p ∈ R, fac n p ≤ (8 / 7 : ℚ) ^ 4 := by
          apply prod_fac_le_pow (by norm_num)
          · intro p hp
            have h7 := prime_ge_seven (Nat.mem_primeFactors.mp (hR_sub hp)).1
              (hR_ne2 p hp) (fun h => h3 (h ▸ hp)) (fun h => h5 (h ▸ hp))
            have := fac_le_prime (hR_sub hp) (by omega) h7
            norm_num at this; linarith
          · exact hR_card
        norm_num at hrest; linarith
  · -- Case a = 5: 33 = 3 * 11 | n
    have h33_dvd : 33 ∣ n := by
      have h1 : 33 ∣ n / 2 ^ a := by
        have h33eq : 2 ^ a + 1 = 33 := by rw [ha5_eq]; norm_num
        rwa [← h33eq]
      exact h1.trans (Nat.div_dvd_of_dvd hdvd_2a)
    have h3_mem : 3 ∈ O :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 3 ∣ 33).trans h33_dvd, hn_pos.ne'⟩⟩
    have h11_mem : 11 ∈ O.erase 3 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 11 ∣ 33).trans h33_dvd, hn_pos.ne'⟩⟩⟩
    let R := (O.erase 3).erase 11
    have hR_sub : R ⊆ n.primeFactors := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hO_sub)
    have hR_ne2 : ∀ p ∈ R, p ≠ 2 := fun p hp => hO_ne2 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hR_ne3 : ∀ p ∈ R, p ≠ 3 := fun p hp => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hR_ne11 : ∀ p ∈ R, p ≠ 11 := fun p hp => Finset.ne_of_mem_erase hp
    have hO_prod' : fac n 3 * (fac n 11 * ∏ p ∈ R, fac n p) = 64 / 33 := by
      have h1 := hO_prod
      rw [ha5_eq, ← Finset.mul_prod_erase O (fac n) h3_mem,
        ← Finset.mul_prod_erase (O.erase 3) (fac n) h11_mem] at h1
      norm_num at h1; exact h1
    have hv2_split : (1 + 3 ^ n.factorization 3).factorization 2 +
        ((1 + 11 ^ n.factorization 11).factorization 2 +
        ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2) = 6 := by
      have h1 := hv2_total
      rw [ha5_eq, ← Finset.add_sum_erase O _ h3_mem, ← Finset.add_sum_erase (O.erase 3) _ h11_mem] at h1
      exact h1
    have hRpos : (0 : ℚ) ≤ ∏ p ∈ R, fac n p :=
      Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
    by_cases he3 : n.factorization 3 = 1
    · have hf3 : fac n 3 = 4 / 3 := by simp [fac, he3]; norm_num
      have hv3 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
        rw [he3]; exact v2_four
      by_cases he11 : n.factorization 11 = 1
      · have hf11 : fac n 11 = 12 / 11 := by simp [fac, he11]; norm_num
        have hv11 : (1 + 11 ^ n.factorization 11).factorization 2 = 2 := by
          rw [he11]; exact v2_twelve
        have hR_v2 : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 ≤ 2 := by omega
        have hR_lt := prod_fac_v2_budget_two_lt hR_sub hR_ne2 hR_ne3 hR_v2
        rw [hf3, hf11] at hO_prod'
        linarith
      · -- e_3 = 1, e_11 >= 2
        have he11_ge2 : 2 ≤ n.factorization 11 := by
          have : n.factorization 11 ≠ 0 := by
            simpa [← Nat.support_factorization] using hO_sub (Finset.mem_of_mem_erase h11_mem)
          omega
        have hf11 : fac n 11 ≤ 122 / 121 := by
          have := fac_le_sq (hO_sub (Finset.mem_of_mem_erase h11_mem)) he11_ge2
          norm_num at this; linarith
        have hv11 : 1 ≤ (1 + 11 ^ n.factorization 11).factorization 2 :=
          v2_one_add_odd_pow_ge_one (by decide) (by decide)
        have hR_v2 : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 ≤ 3 := by omega
        have hR_card : R.card ≤ 3 := by
          have h1 : R.card = ∑ _p ∈ R, 1 := by simp
          have h2 : ∑ _p ∈ R, 1 ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum fun p hp => v2_one_add_odd_pow_ge_one (Nat.mem_primeFactors.mp (hR_sub hp)).1 (hR_ne2 p hp)
          omega
        have hR_ge : (88 / 61 : ℚ) ≤ ∏ p ∈ R, fac n p := by
          rw [hf3] at hO_prod'; nlinarith
        by_cases h71 : 7 ∈ R ∧ n.factorization 7 = 1
        · rcases h71 with ⟨h7, he7⟩
          have hv7 : (1 + 7 ^ n.factorization 7).factorization 2 = 3 := by
            rw [he7]; exact v2_eight
          have hR_erase_empty : R.erase 7 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            have h1 := hR_v2
            rw [← Finset.add_sum_erase R _ h7, hv7] at h1
            have hvp := v2_one_add_odd_pow_ge_one (e := n.factorization p)
              (Nat.mem_primeFactors.mp (hR_sub (Finset.mem_of_mem_erase hp))).1
              (hR_ne2 p (Finset.mem_of_mem_erase hp))
            have hle := Finset.single_le_sum (f := fun q => (1 + q ^ n.factorization q).factorization 2)
              (fun _ _ => Nat.zero_le _) hp
            omega
          have hReq : R = {7} := by
            ext p
            simp only [Finset.mem_singleton]
            constructor
            · intro hp
              by_contra hne
              have : p ∈ R.erase 7 := Finset.mem_erase.mpr ⟨hne, hp⟩
              rw [hR_erase_empty] at this; exact Finset.notMem_empty p this
            · rintro rfl; exact h7
          rw [hReq, Finset.prod_singleton] at hR_ge
          have hf7 : fac n 7 = 8 / 7 := by simp [fac, he7]; norm_num
          linarith
        · -- Either 7 not in R or e_7 >= 2
          have hnot5_bound : ∀ p ∈ R, p ≠ 5 → fac n p ≤ 14 / 13 := by
            intro p hp hp5
            by_cases hp7 : p = 7
            · subst hp7
              have he7_ge2 : 2 ≤ n.factorization 7 := by
                have hne : n.factorization 7 ≠ 0 := by simpa [← Nat.support_factorization] using hR_sub hp
                have hne1 : n.factorization 7 ≠ 1 := fun h => h71 ⟨hp, h⟩
                omega
              have hsq := fac_le_sq (hR_sub hp) he7_ge2
              norm_num at hsq; linarith
            · have h13 := prime_ge_thirteen (Nat.mem_primeFactors.mp (hR_sub hp)).1
                (hR_ne2 p hp) (hR_ne3 p hp) hp5 hp7 (hR_ne11 p hp)
              have := fac_le_prime (hR_sub hp) (by omega) h13
              norm_num at this; linarith
          by_cases h5 : 5 ∈ R
          · rw [← Finset.mul_prod_erase R (fac n) h5] at hR_ge
            have hf5 : fac n 5 ≤ 6 / 5 := by
              have := fac_le_prime (hR_sub h5) (by omega) (le_refl 5); norm_num at this; linarith
            have hrest : ∏ p ∈ R.erase 5, fac n p ≤ (14 / 13 : ℚ) ^ 2 := by
              apply prod_fac_le_pow (by norm_num)
              · intro p hp
                exact hnot5_bound p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
              · rw [Finset.card_erase_of_mem h5]; omega
            have hpos : (0 : ℚ) ≤ ∏ p ∈ R.erase 5, fac n p :=
              Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
            norm_num at hrest; nlinarith
          · have hrest : ∏ p ∈ R, fac n p ≤ (14 / 13 : ℚ) ^ 3 :=
              prod_fac_le_pow (by norm_num) (fun p hp => hnot5_bound p hp (fun h => h5 (h ▸ hp))) hR_card
            norm_num at hrest; linarith
    · -- e_3 >= 2
      have he3_ge2 : 2 ≤ n.factorization 3 := by
        have : n.factorization 3 ≠ 0 := by simpa [← Nat.support_factorization] using hO_sub h3_mem
        omega
      have hf3 : fac n 3 ≤ 10 / 9 := by
        have := fac_le_sq (hO_sub h3_mem) he3_ge2; norm_num at this; linarith
      have hf11 : fac n 11 ≤ 12 / 11 := by
        have := fac_le_prime (hO_sub (Finset.mem_of_mem_erase h11_mem)) (by omega) (le_refl 11)
        norm_num at this; linarith
      have hv3 := v2_one_add_odd_pow_ge_one (p := 3) (e := n.factorization 3) (by decide) (by decide)
      have hv11 := v2_one_add_odd_pow_ge_one (p := 11) (e := n.factorization 11) (by decide) (by decide)
      have hR_card : R.card ≤ 4 := by
        have h1 : R.card = ∑ _p ∈ R, 1 := by simp
        have h2 : ∑ _p ∈ R, 1 ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum fun p hp => v2_one_add_odd_pow_ge_one (Nat.mem_primeFactors.mp (hR_sub hp)).1 (hR_ne2 p hp)
        omega
      have hR_ge : (8 / 5 : ℚ) ≤ ∏ p ∈ R, fac n p := by
        have h1 : (0 : ℚ) ≤ fac n 11 * ∏ p ∈ R, fac n p :=
          mul_nonneg (by linarith [fac_ge_one n 11]) hRpos
        have h2 : fac n 3 * (fac n 11 * ∏ p ∈ R, fac n p) ≤ (10 / 9) * ((12 / 11) * ∏ p ∈ R, fac n p) := by
          have h3 : fac n 11 * ∏ p ∈ R, fac n p ≤ (12 / 11) * ∏ p ∈ R, fac n p :=
            mul_le_mul_of_nonneg_right hf11 hRpos
          exact mul_le_mul hf3 h3 h1 (by norm_num)
        linarith
      by_cases h5 : 5 ∈ R
      · rw [← Finset.mul_prod_erase R (fac n) h5] at hR_ge
        have hf5 : fac n 5 ≤ 6 / 5 := by
          have := fac_le_prime (hR_sub h5) (by omega) (le_refl 5); norm_num at this; linarith
        let R5 := R.erase 5
        have hR5_ge : (4 / 3 : ℚ) ≤ ∏ p ∈ R5, fac n p := by
          have hpos : (0 : ℚ) ≤ ∏ p ∈ R5, fac n p :=
            Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
          nlinarith
        have hR5_card : R5.card ≤ 3 := by rw [Finset.card_erase_of_mem h5]; omega
        by_cases h7 : 7 ∈ R5
        · rw [← Finset.mul_prod_erase R5 (fac n) h7] at hR5_ge
          have hf7 : fac n 7 ≤ 8 / 7 := by
            have := fac_le_prime (hR_sub (Finset.mem_of_mem_erase h7)) (by omega) (le_refl 7)
            norm_num at this; linarith
          have hrest : ∏ p ∈ R5.erase 7, fac n p ≤ (14 / 13 : ℚ) ^ 2 := by
            apply prod_fac_le_pow (by norm_num)
            · intro p hp
              have hpR5 := Finset.mem_of_mem_erase hp
              have hpR := Finset.mem_of_mem_erase hpR5
              have h13 := prime_ge_thirteen (Nat.mem_primeFactors.mp (hR_sub hpR)).1
                (hR_ne2 p hpR) (hR_ne3 p hpR) (Finset.ne_of_mem_erase hpR5)
                (Finset.ne_of_mem_erase hp) (hR_ne11 p hpR)
              have := fac_le_prime (hR_sub hpR) (by omega) h13
              norm_num at this; linarith
            · rw [Finset.card_erase_of_mem h7]; omega
          have hpos : (0 : ℚ) ≤ ∏ p ∈ R5.erase 7, fac n p :=
            Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
          norm_num at hrest; nlinarith
        · have hrest : ∏ p ∈ R5, fac n p ≤ (14 / 13 : ℚ) ^ 3 := by
            apply prod_fac_le_pow (by norm_num)
            · intro p hp
              have hpR := Finset.mem_of_mem_erase hp
              have h13 := prime_ge_thirteen (Nat.mem_primeFactors.mp (hR_sub hpR)).1
                (hR_ne2 p hpR) (hR_ne3 p hpR) (Finset.ne_of_mem_erase hp)
                (fun h => h7 (h ▸ hp)) (hR_ne11 p hpR)
              have := fac_le_prime (hR_sub hpR) (by omega) h13
              norm_num at this; linarith
            · exact hR5_card
          norm_num at hrest; linarith
      · by_cases h7 : 7 ∈ R
        · rw [← Finset.mul_prod_erase R (fac n) h7] at hR_ge
          have hf7 : fac n 7 ≤ 8 / 7 := by
            have := fac_le_prime (hR_sub h7) (by omega) (le_refl 7); norm_num at this; linarith
          have hrest : ∏ p ∈ R.erase 7, fac n p ≤ (14 / 13 : ℚ) ^ 3 := by
            apply prod_fac_le_pow (by norm_num)
            · intro p hp
              have hpR := Finset.mem_of_mem_erase hp
              have h13 := prime_ge_thirteen (Nat.mem_primeFactors.mp (hR_sub hpR)).1
                (hR_ne2 p hpR) (hR_ne3 p hpR) (fun h => h5 (h ▸ hpR))
                (Finset.ne_of_mem_erase hp) (hR_ne11 p hpR)
              have := fac_le_prime (hR_sub hpR) (by omega) h13
              norm_num at this; linarith
            · rw [Finset.card_erase_of_mem h7]; omega
          have hpos : (0 : ℚ) ≤ ∏ p ∈ R.erase 7, fac n p :=
            Finset.prod_nonneg fun p _ => by linarith [fac_ge_one n p]
          norm_num at hrest; nlinarith
        · have hrest : ∏ p ∈ R, fac n p ≤ (14 / 13 : ℚ) ^ 4 := by
            apply prod_fac_le_pow (by norm_num)
            · intro p hp
              have h13 := prime_ge_thirteen (Nat.mem_primeFactors.mp (hR_sub hp)).1
                (hR_ne2 p hp) (hR_ne3 p hp) (fun h => h5 (h ▸ hp))
                (fun h => h7 (h ▸ hp)) (hR_ne11 p hp)
              have := fac_le_prime (hR_sub hp) (by omega) h13
              norm_num at this; linarith
            · exact hR_card
          norm_num at hrest; linarith
