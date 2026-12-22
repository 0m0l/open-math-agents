import OMAStatements.S_oeis_a274721

open OMA.S_oeis_a274721 hiding main

namespace OMA.R_oeis_a274721_R1

def H1 : Prop := ∀ n : ℕ, 4 < n → ¬ ∃ k < 5 ^ n, 13 ^ n ∣ k ^ 2 + 1

def H2 : Prop := ∀ n : ℕ, 4 < n → ¬ ∃ k < 5 ^ n, 17 ^ n ∣ k ^ 2 + 1

lemma not_four_dvd_sq_add_one (k : ℕ) : ¬ 4 ∣ k ^ 2 + 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · intro ⟨q, hq⟩
    have h1 : (m + m) ^ 2 + 1 = 4 * m ^ 2 + 1 := by ring
    omega
  · intro ⟨q, hq⟩
    have h1 : (2 * m + 1) ^ 2 + 1 = 4 * (m ^ 2 + m) + 2 := by ring
    omega

lemma not_three_dvd_sq_add_one (k : ℕ) : ¬ 3 ∣ k ^ 2 + 1 := by
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  intro h
  have h0 : (k ^ 2 + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have h1 : (k ^ 2 + 1) % 3 = ((k % 3) ^ 2 + 1) % 3 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rcases hmod with hm | hm | hm <;> rw [hm] at h1 <;> omega

lemma not_five_dvd_of_five_pow_dvd {n k : ℕ} (hn : 1 ≤ n) (hd : 5 ^ n ∣ k ^ 2 + 1) :
    ¬ 5 ∣ k := by
  intro h5k
  have h5_dvd_pow : 5 ∣ 5 ^ n := dvd_pow_self 5 (by omega)
  have h5_sq_add_1 : 5 ∣ k ^ 2 + 1 := h5_dvd_pow.trans hd
  have h5_sq : 5 ∣ k ^ 2 := dvd_trans h5k (by simp [sq])
  have h5_1 : 5 ∣ 1 := (Nat.dvd_add_right h5_sq).mp h5_sq_add_1
  omega

lemma hensel_five_root (n : ℕ) (hn : 1 ≤ n) : ∃ k < 5 ^ n, 5 ^ n ∣ k ^ 2 + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨2, by decide, by decide⟩
  | succ m hm ih =>
    rcases ih with ⟨k, hk_lt, hk_dvd⟩
    rcases hk_dvd with ⟨q, hq⟩
    set t : ℕ := (8 * q * k) % 5
    have ht_lt : t < 5 := Nat.mod_lt _ (by decide)
    refine ⟨k + t * 5 ^ m, ?_, ?_⟩
    · calc
        k + t * 5 ^ m < 5 ^ m + t * 5 ^ m := by omega
        _ = (1 + t) * 5 ^ m := by ring
        _ ≤ 5 * 5 ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = 5 ^ (m + 1) := by ring
    · have h5_dvd_lift : 5 ∣ q + 2 * k * (8 * q * k) := by
        have h_alg : q + 2 * k * (8 * q * k) = q * (1 + 16 * k ^ 2) := by ring
        rw [h_alg]
        have hk2 : k ^ 2 + 1 = 5 ^ m * q := hq
        have h_mod : 1 + 16 * k ^ 2 + 15 = 16 * (k ^ 2 + 1) := by ring
        have h5_pow : 5 ∣ 5 ^ m := dvd_pow_self 5 (by omega)
        have h5_rhs : 5 ∣ 16 * (k ^ 2 + 1) := by
          rw [hk2]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h5_pow q) 16
        have h5_15 : 5 ∣ 15 := by decide
        have h5_fac : 5 ∣ 1 + 16 * k ^ 2 := by
          rw [← Nat.dvd_add_left h5_15]
          rw [h_mod]
          exact h5_rhs
        exact dvd_mul_of_dvd_right h5_fac q
      have ht_mod : (q + 2 * k * t) % 5 = (q + 2 * k * (8 * q * k)) % 5 := by
        simp [t, Nat.add_mod, Nat.mul_mod]
      have h5_dvd_qt : 5 ∣ q + 2 * k * t := by
        rw [Nat.dvd_iff_mod_eq_zero, ht_mod, ← Nat.dvd_iff_mod_eq_zero]
        exact h5_dvd_lift
      rcases h5_dvd_qt with ⟨r, hr⟩
      have h_pow_le : m + 1 ≤ 2 * m := by omega
      have h_pow_dvd : 5 ^ (m + 1) ∣ 5 ^ (2 * m) := Nat.pow_dvd_pow 5 h_pow_le
      have h_expand : (k + t * 5 ^ m) ^ 2 + 1 =
          5 ^ m * (q + 2 * k * t) + t ^ 2 * 5 ^ (2 * m) := by
        calc
          (k + t * 5 ^ m) ^ 2 + 1 = (k ^ 2 + 1) + 2 * k * t * 5 ^ m + t ^ 2 * (5 ^ m) ^ 2 := by
            ring
          _ = 5 ^ m * q + 2 * k * t * 5 ^ m + t ^ 2 * 5 ^ (2 * m) := by
            rw [hq, ← pow_mul, mul_comm m 2]
          _ = 5 ^ m * (q + 2 * k * t) + t ^ 2 * 5 ^ (2 * m) := by ring
      rw [h_expand, hr]
      have h_first : 5 ^ (m + 1) ∣ 5 ^ m * (5 * r) := by
        refine ⟨r, ?_⟩
        ring
      exact dvd_add h_first (dvd_mul_of_dvd_right h_pow_dvd _)

lemma exists_five_root (n : ℕ) (hn : 1 ≤ n) :
    A034939 n < 5 ^ n ∧ 5 ^ n ∣ (A034939 n) ^ 2 + 1 := by
  obtain ⟨k, hk_lt, hk_dvd⟩ := hensel_five_root n hn
  have hne : {k : ℕ | 5 ^ n ∣ k ^ 2 + 1}.Nonempty := ⟨k, hk_dvd⟩
  have h_mem : 5 ^ n ∣ (A034939 n) ^ 2 + 1 := Nat.sInf_mem hne
  have h_le : A034939 n ≤ k := Nat.sInf_le hk_dvd
  exact ⟨lt_of_le_of_lt h_le hk_lt, h_mem⟩

lemma two_roots_mod_five_pow (n : ℕ) (hn : 1 ≤ n) :
    (∀ k < 5 ^ n, 5 ^ n ∣ k ^ 2 + 1 → k = A034939 n ∨ k = 5 ^ n - A034939 n) ∧
    (¬ 5 ^ (n + 1) ∣ (A034939 n) ^ 2 + 1 ∨ ¬ 5 ^ (n + 1) ∣ (5 ^ n - A034939 n) ^ 2 + 1) := by
  obtain ⟨hr_lt, hr_dvd⟩ := exists_five_root n hn
  set r := A034939 n
  have hr_pos : 0 < r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    rw [h0] at hr_dvd
    norm_num at hr_dvd
    omega
  constructor
  · intro k hk_lt hk_dvd
    have hr_le_k : r ≤ k := Nat.sInf_le hk_dvd
    have h_diff_dvd : 5 ^ n ∣ (k - r) * (k + r) := by
      have h_eq : (k - r) * (k + r) + (r ^ 2 + 1) = k ^ 2 + 1 := by
        zify [hr_le_k]
        ring
      exact (Nat.dvd_add_left hr_dvd).mp (h_eq ▸ hk_dvd)
    have h5_not_both : ¬ (5 ∣ k - r ∧ 5 ∣ k + r) := by
      rintro ⟨h1, h2⟩
      have h_sum : 5 ∣ (k - r) + (k + r) := dvd_add h1 h2
      have h_eq : (k - r) + (k + r) = 2 * k := by omega
      rw [h_eq] at h_sum
      have h5k : 5 ∣ k := (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h_sum |>.resolve_left (by decide)
      exact not_five_dvd_of_five_pow_dvd hn hk_dvd h5k
    rcases not_and_or.mp h5_not_both with h5_not_sub | h5_not_add
    · have hcop : Nat.Coprime (5 ^ n) (k - r) :=
        Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5_not_sub)
      have hdvd : 5 ^ n ∣ k + r := hcop.dvd_of_dvd_mul_left h_diff_dvd
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by nlinarith
      have hq_lt2 : q < 2 := by
        have h_pow_pos : 0 < 5 ^ n := by positivity
        nlinarith
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq
      right
      omega
    · have hcop : Nat.Coprime (5 ^ n) (k + r) :=
        Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5_not_add)
      have hdvd : 5 ^ n ∣ k - r := hcop.dvd_of_dvd_mul_right h_diff_dvd
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hq_ne
        have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_ne
        have : 5 ^ n ≤ k - r := by nlinarith
        omega
      rw [hq0, mul_zero] at hq
      left
      omega
  · by_contra h_both
    push Not at h_both
    rcases h_both with ⟨h_r, h_sub⟩
    have h_expand : (5 ^ n - r) ^ 2 + 1 + 2 * 5 ^ n * r = 5 ^ (2 * n) + (r ^ 2 + 1) := by
      have hle : r ≤ 5 ^ n := le_of_lt hr_lt
      zify [hle]
      ring
    have h_pow_dvd : 5 ^ (n + 1) ∣ 5 ^ (2 * n) := Nat.pow_dvd_pow 5 (by omega)
    have h_rhs : 5 ^ (n + 1) ∣ 5 ^ (2 * n) + (r ^ 2 + 1) := dvd_add h_pow_dvd h_r
    have h_mid : 5 ^ (n + 1) ∣ 2 * 5 ^ n * r := by
      rw [← h_expand] at h_rhs
      exact (Nat.dvd_add_right h_sub).mp h_rhs
    have h_mul_eq : 2 * 5 ^ n * r = 5 ^ n * (2 * r) := by ring
    have h_pow_eq : 5 ^ (n + 1) = 5 ^ n * 5 := by ring
    rw [h_mul_eq, h_pow_eq] at h_mid
    have h5_2r : 5 ∣ 2 * r := Nat.dvd_of_mul_dvd_mul_left (by positivity) h_mid
    have h5_r : 5 ∣ r := (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5_2r |>.resolve_left (by decide)
    exact not_five_dvd_of_five_pow_dvd hn hr_dvd h5_r

lemma no_other_prime_beats_five {n k : ℕ} (hn : 1 < n) (hk_lt : k < 5 ^ n)
    (hk_dvd : 5 ^ n ∣ k ^ 2 + 1) (hk_not_succ : ¬ 5 ^ (n + 1) ∣ k ^ 2 + 1) :
    maxExp (k ^ 2 + 1) = n := by
  set m := k ^ 2 + 1
  have hm_ne : m ≠ 0 := Nat.succ_ne_zero _
  have hm_lt : m < 5 ^ (2 * n) := by
    have h5n_pos : 1 ≤ 5 ^ n := Nat.one_le_pow n 5 (by decide)
    have hle : k ≤ 5 ^ n - 1 := by omega
    calc
      k ^ 2 + 1 ≤ (5 ^ n - 1) ^ 2 + 1 := by gcongr
      _ < (5 ^ n) ^ 2 := by
        zify [h5n_pos]
        have h5n_gt : (1 : ℤ) < (5 : ℤ) ^ n := by
          have : 1 < 5 ^ n := one_lt_pow₀ (by decide) (by omega)
          exact_mod_cast this
        nlinarith
      _ = 5 ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
  have h5_fac : m.factorization 5 = n := by
    have h_le : n ≤ m.factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hm_ne).mp hk_dvd
    have h_not_le : ¬ n + 1 ≤ m.factorization 5 := by
      intro h_ge
      exact hk_not_succ ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hm_ne).mpr h_ge)
    omega
  have h5_mem : 5 ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by decide, dvd_trans (dvd_pow_self 5 (by omega)) hk_dvd, hm_ne⟩
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hp_prime, hp_dvd, _⟩
    by_contra hp_gt
    push Not at hp_gt
    have hp_ge : n + 1 ≤ m.factorization p := hp_gt
    have hp_pow_dvd : p ^ n ∣ m :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hm_ne).mpr (by omega)
    rcases lt_trichotomy p 5 with hp_lt5 | rfl | hp_gt5
    · have hp23 : p = 2 ∨ p = 3 := by
        rcases hp_prime.eq_two_or_odd with rfl | hp_odd
        · left; rfl
        · right; have := hp_prime.two_le; omega
      rcases hp23 with rfl | rfl
      · have h4_dvd : 2 ^ 2 ∣ m := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n)) hp_pow_dvd
        exact not_four_dvd_sq_add_one k h4_dvd
      · exact not_three_dvd_sq_add_one k hp_dvd
    · exact absurd hp_ge (by omega)
    · have hcop : Nat.Coprime (5 ^ n) (p ^ n) := by
        refine Nat.Coprime.pow n n ?_
        exact (Nat.coprime_primes (by decide) hp_prime).mpr (by omega)
      have h_mul_dvd : 5 ^ n * p ^ n ∣ m := hcop.mul_dvd_of_dvd_of_dvd hk_dvd hp_pow_dvd
      have h_mul_le : 5 ^ n * p ^ n ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) h_mul_dvd
      have h_pow_lt : 5 ^ n < p ^ n := Nat.pow_lt_pow_left hp_gt5 (by omega)
      have h_5_2n : 5 ^ (2 * n) = 5 ^ n * 5 ^ n := by rw [← pow_add, two_mul]
      have : 5 ^ (2 * n) < m := by
        calc
          5 ^ (2 * n) = 5 ^ n * 5 ^ n := h_5_2n
          _ < 5 ^ n * p ^ n := Nat.mul_lt_mul_of_pos_left h_pow_lt (by positivity)
          _ ≤ m := h_mul_le
      omega
  · calc
      n = m.factorization 5 := h5_fac.symm
      _ ≤ m.primeFactors.sup m.factorization := Finset.le_sup h5_mem

lemma only_13_and_17_compete {n k : ℕ} (hn : 1 < n) (hk_lt : k < 5 ^ n)
    (hmax : maxExp (k ^ 2 + 1) = n) (hk_not_five : ¬ 5 ^ n ∣ k ^ 2 + 1) :
    13 ^ n ∣ k ^ 2 + 1 ∨ 17 ^ n ∣ k ^ 2 + 1 := by
  set m := k ^ 2 + 1
  have hm_ne : m ≠ 0 := Nat.succ_ne_zero _
  have hne : m.primeFactors.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : maxExp m = 0 := by simp [maxExp, h_empty]
    omega
  obtain ⟨p, hp_mem, hp_sup⟩ := Finset.exists_mem_eq_sup m.primeFactors hne m.factorization
  have hp_fac : m.factorization p = n := by
    rw [← hp_sup]
    exact hmax
  rw [Nat.mem_primeFactors] at hp_mem
  rcases hp_mem with ⟨hp_prime, hp_dvd, _⟩
  have hp_pow_dvd : p ^ n ∣ m :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hm_ne).mpr (by omega)
  have hp_ne_5 : p ≠ 5 := by
    intro h5
    rw [h5] at hp_pow_dvd
    exact hk_not_five hp_pow_dvd
  have hp_ne_2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_pow_dvd
    have h4_dvd : 2 ^ 2 ∣ m := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n)) hp_pow_dvd
    exact not_four_dvd_sq_add_one k h4_dvd
  have hp_ne_3 : p ≠ 3 := by
    intro h3
    rw [h3] at hp_dvd
    exact not_three_dvd_sq_add_one k hp_dvd
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_sq_neg1 : IsSquare (-1 : ZMod p) := by
    refine ⟨(k : ZMod p), ?_⟩
    have h0 : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hp_dvd
    push_cast at h0
    linear_combination -h0
  have hp_mod4_ne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hp_sq_neg1
  have hp_odd : p % 2 = 1 := by
    have := hp_prime.eq_two_or_odd
    omega
  have hp_mod4 : p % 4 = 1 := by omega
  have hm_lt : m < 25 ^ n := by
    have h5n_pos : 1 ≤ 5 ^ n := Nat.one_le_pow n 5 (by decide)
    have hle : k ≤ 5 ^ n - 1 := by omega
    calc
      k ^ 2 + 1 ≤ (5 ^ n - 1) ^ 2 + 1 := by gcongr
      _ < (5 ^ n) ^ 2 := by
        zify [h5n_pos]
        have h5n_gt : (1 : ℤ) < (5 : ℤ) ^ n := by
          have : 1 < 5 ^ n := one_lt_pow₀ (by decide : 1 < 5) (by omega)
          exact_mod_cast this
        nlinarith
      _ = 25 ^ n := by
        have h25 : (25 : ℕ) = 5 ^ 2 := by decide
        rw [h25, ← pow_mul, ← pow_mul, mul_comm n 2]
  have hp_pow_lt : p ^ n < 25 ^ n := lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hp_pow_dvd) hm_lt
  have hp_lt_25 : p < 25 := (Nat.pow_lt_pow_iff_left (by omega : n ≠ 0)).mp hp_pow_lt
  have hp_13_17 : p = 13 ∨ p = 17 := by
    interval_cases p <;>
      first | exact absurd hp_prime (by decide) | omega
  rcases hp_13_17 with rfl | rfl
  · exact Or.inl hp_pow_dvd
  · exact Or.inr hp_pow_dvd

lemma small_cases_bound (n r : ℕ) (hn : 1 < n) (hr_lt : r < 5 ^ n) (hr_dvd : 5 ^ n ∣ r ^ 2 + 1)
    (hr_not_succ : ¬ 5 ^ (n + 1) ∣ r ^ 2 + 1)
    (h_no13 : ∀ k < r, ¬ 13 ^ n ∣ k ^ 2 + 1)
    (h_no17 : ∀ k < r, ¬ 17 ^ n ∣ k ^ 2 + 1)
    (h_no5 : ∀ k < r, ¬ 5 ^ n ∣ k ^ 2 + 1) :
    a n = r := by
  have h_max : maxExp (r ^ 2 + 1) = n := no_other_prime_beats_five hn hr_lt hr_dvd hr_not_succ
  have h_le : a n ≤ r := Nat.sInf_le h_max
  have h_mem : maxExp ((a n) ^ 2 + 1) = n :=
    Nat.sInf_mem (s := {k : ℕ | maxExp (k ^ 2 + 1) = n}) ⟨r, h_max⟩
  by_contra h_ne
  have h_lt : a n < r := lt_of_le_of_ne h_le h_ne
  have h_lt_5n : a n < 5 ^ n := lt_trans h_lt hr_lt
  rcases only_13_and_17_compete hn h_lt_5n h_mem (h_no5 (a n) h_lt) with h13 | h17
  · exact h_no13 (a n) h_lt h13
  · exact h_no17 (a n) h_lt h17

lemma a_eq_A034939_of_small {n r : ℕ} (hn : 1 < n) (hr_lt : r < 5 ^ n)
    (hr_dvd : 5 ^ n ∣ r ^ 2 + 1) (hr_not_succ : ¬ 5 ^ (n + 1) ∣ r ^ 2 + 1)
    (h_no5 : ∀ k < r, ¬ 5 ^ n ∣ k ^ 2 + 1)
    (h_no13 : ∀ k < r, ¬ 13 ^ n ∣ k ^ 2 + 1)
    (h_no17 : ∀ k < r, ¬ 17 ^ n ∣ k ^ 2 + 1) :
    a n = A034939 n := by
  have ha : a n = r := small_cases_bound n r hn hr_lt hr_dvd hr_not_succ h_no13 h_no17 h_no5
  have hA : A034939 n = r := by
    apply le_antisymm
    · exact Nat.sInf_le hr_dvd
    · by_contra hlt
      push Not at hlt
      have hmem : 5 ^ n ∣ (A034939 n) ^ 2 + 1 :=
        Nat.sInf_mem (⟨r, hr_dvd⟩ : {k : ℕ | 5 ^ n ∣ k ^ 2 + 1}.Nonempty)
      exact h_no5 (A034939 n) hlt hmem
  rw [ha, hA]

lemma small_n4_no5 : ∀ k < 182, ¬ 5 ^ 4 ∣ k ^ 2 + 1 := by
  intro k hk ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by nlinarith
  have hq_le : q ≤ 52 := by nlinarith
  have hk_lt : k < 625 := by omega
  have h_mod : (k ^ 2 + 1) % 5 ^ 4 = 0 := by omega
  have h_lt2 : k < 64 ∨ (64 ≤ k ∧ k < 128) ∨ (128 ≤ k ∧ k < 182) := by omega
  rcases h_lt2 with hk1 | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · have : ∀ x < 64, ¬ 5 ^ 4 ∣ x ^ 2 + 1 := by decide
    exact this k hk1 ⟨q, hq⟩
  · have : ∀ x < 64, ¬ 5 ^ 4 ∣ (64 + x) ^ 2 + 1 := by decide
    have hx : k - 64 < 64 := by omega
    have hkeq : k = 64 + (k - 64) := by omega
    rw [hkeq] at hq
    exact this (k - 64) hx ⟨q, hq⟩
  · have : ∀ x < 54, ¬ 5 ^ 4 ∣ (128 + x) ^ 2 + 1 := by decide
    have hx : k - 128 < 54 := by omega
    have hkeq : k = 128 + (k - 128) := by omega
    rw [hkeq] at hq
    exact this (k - 128) hx ⟨q, hq⟩

lemma small_n4_no13 : ∀ k < 182, ¬ 13 ^ 4 ∣ k ^ 2 + 1 := by
  intro k hk ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by nlinarith
  have hq_le : q ≤ 1 := by nlinarith
  have hq1 : q = 1 := by omega
  rw [hq1, mul_one] at hq
  have hk_le : k ≤ 168 ∨ 169 ≤ k := by omega
  rcases hk_le with h1 | h2 <;> nlinarith

lemma small_n4_no17 : ∀ k < 182, ¬ 17 ^ 4 ∣ k ^ 2 + 1 := by
  intro k hk ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by nlinarith
  have hq_le : q ≤ 0 := by nlinarith
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274721.main := by
  intro hH1 hH2 n hn
  have h_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ 4 < n := by omega
  rcases h_cases with rfl | rfl | rfl | hn4
  · left
    exact a_eq_A034939_of_small (n := 2) (r := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · left
    exact a_eq_A034939_of_small (n := 3) (r := 57) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · left
    exact a_eq_A034939_of_small (n := 4) (r := 182) (by decide) (by decide) (by decide) (by decide)
      small_n4_no5 small_n4_no13 small_n4_no17
  · have hn1 : 1 ≤ n := by omega
    have hn_gt1 : 1 < n := by omega
    obtain ⟨hr_lt, hr_dvd⟩ := exists_five_root n hn1
    obtain ⟨h_only, h_not_both⟩ := two_roots_mod_five_pow n hn1
    have h_exists_max : ∃ k0 < 5 ^ n, maxExp (k0 ^ 2 + 1) = n := by
      rcases h_not_both with hr_not | hsub_not
      · exact ⟨A034939 n, hr_lt, no_other_prime_beats_five hn_gt1 hr_lt hr_dvd hr_not⟩
      · have hsub_lt : 5 ^ n - A034939 n < 5 ^ n := by
          have hr_pos : 0 < A034939 n := by
            by_contra hr0
            have h0 : A034939 n = 0 := by omega
            rw [h0] at hr_dvd
            norm_num at hr_dvd
            omega
          omega
        have hsub_dvd : 5 ^ n ∣ (5 ^ n - A034939 n) ^ 2 + 1 := by
          have h_expand : (5 ^ n - A034939 n) ^ 2 + 1 + 2 * 5 ^ n * A034939 n =
              5 ^ (2 * n) + ((A034939 n) ^ 2 + 1) := by
            zify [le_of_lt hr_lt]
            ring
          have h_pow_dvd : 5 ^ n ∣ 5 ^ (2 * n) := Nat.pow_dvd_pow 5 (by omega)
          have h_rhs : 5 ^ n ∣ 5 ^ (2 * n) + ((A034939 n) ^ 2 + 1) := dvd_add h_pow_dvd hr_dvd
          rw [← h_expand] at h_rhs
          have h_mid : 5 ^ n ∣ 2 * 5 ^ n * A034939 n := ⟨2 * A034939 n, by ring⟩
          exact (Nat.dvd_add_left h_mid).mp h_rhs
        exact ⟨5 ^ n - A034939 n, hsub_lt, no_other_prime_beats_five hn_gt1 hsub_lt hsub_dvd hsub_not⟩
    rcases h_exists_max with ⟨k0, hk0_lt, hk0_max⟩
    have ha_le : a n ≤ k0 := Nat.sInf_le hk0_max
    have ha_lt : a n < 5 ^ n := lt_of_le_of_lt ha_le hk0_lt
    have ha_mem : maxExp ((a n) ^ 2 + 1) = n :=
      Nat.sInf_mem (s := {k : ℕ | maxExp (k ^ 2 + 1) = n}) ⟨k0, hk0_max⟩
    have ha_five_dvd : 5 ^ n ∣ (a n) ^ 2 + 1 := by
      by_contra ha_not_five
      rcases only_13_and_17_compete hn_gt1 ha_lt ha_mem ha_not_five with h13 | h17
      · exact hH1 n hn4 ⟨a n, ha_lt, h13⟩
      · exact hH2 n hn4 ⟨a n, ha_lt, h17⟩
    exact h_only (a n) ha_lt ha_five_dvd

end OMA.R_oeis_a274721_R1
