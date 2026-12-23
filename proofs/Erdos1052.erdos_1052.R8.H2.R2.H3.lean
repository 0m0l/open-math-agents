import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R2

open Finset

private lemma prod_le_prod_of_subset_rat {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℚ} (hsub : s ⊆ t) (hnn : ∀ x ∈ s, 0 ≤ f x) (hge1 : ∀ x ∈ t, x ∉ s → 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hsplit : ∏ x ∈ t, f x = (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x) :=
    (Finset.prod_sdiff hsub).symm
  have h1_aux : ∀ u : Finset α, (∀ x ∈ u, (1 : ℚ) ≤ f x) → (1 : ℚ) ≤ ∏ x ∈ u, f x := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | insert a u ha ih =>
      intro hu
      rw [Finset.prod_insert ha]
      have ha1 : (1 : ℚ) ≤ f a := hu a (Finset.mem_insert_self a u)
      have hu1 : (1 : ℚ) ≤ ∏ x ∈ u, f x := ih (fun x hx => hu x (Finset.mem_insert_of_mem hx))
      nlinarith
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x :=
    h1_aux (t \ s) (fun x hx => hge1 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)
  have h2 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg hnn
  rw [hsplit]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right h1 h2

open scoped BigOperators

private lemma udiv_prod_eq_two_mul_h3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hne0 : n ≠ 0 := hpos.ne'
  refine ⟨hpos, ?_⟩
  let U : Finset ℕ := n.divisors.filter (fun d => Nat.Coprime d (n / d))
  have hn_mem : n ∈ U := by
    simp only [U, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, hne0⟩, ?_⟩
    rw [Nat.div_self hpos]
    exact Nat.coprime_one_right n
  have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hlt⟩, hd, hc⟩
      exact ⟨hlt.ne, ⟨hd, hne0⟩, hc⟩
    · rintro ⟨hne, ⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hne0 (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    have h1 := Finset.sum_erase_add U id hn_mem
    rw [← hproper] at h1
    have h2 : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d = n := hn.1
    simp only [id] at h1
    omega
  let φ : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hprod_all : φ n.primeFactors = n := by
    dsimp [φ]
    exact (Nat.prod_primeFactors_pow_factorization hne0).symm
  have hsum_powerset : ∑ S ∈ n.primeFactors.powerset, φ S =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    have h1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.prod_congr rfl (fun p _ => add_comm 1 _)
    rw [h1, Finset.prod_add (f := fun p => p ^ n.factorization p) (g := fun _ => (1 : ℕ))]
    apply Finset.sum_congr rfl
    intro S _
    simp [φ]
  have hsum_eq : ∑ S ∈ n.primeFactors.powerset, φ S = ∑ d ∈ U, d := by
    refine Finset.sum_bij (fun S _ => φ S) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS
      have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
      have hmul : φ S * φ (n.primeFactors \ S) = n := by
        dsimp [φ]
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
        exact hprod_all
      have hdvd : φ S ∣ n := ⟨φ (n.primeFactors \ S), hmul.symm⟩
      have hposS : 0 < φ S := Finset.prod_pos (fun p hp =>
        Nat.pow_pos (Nat.prime_of_mem_primeFactors (hsub hp)).pos)
      have hdiv : n / φ S = φ (n.primeFactors \ S) := by
        conv_lhs => rw [← hmul]
        exact Nat.mul_div_cancel_left _ hposS
      simp only [U, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hdvd, hne0⟩, ?_⟩
      rw [hdiv]
      refine Nat.coprime_prod_left_iff.mpr (fun p hp => Nat.coprime_prod_right_iff.mpr (fun q hq => ?_))
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub hp)
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne_pq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp_prime.coprime_iff_not_dvd.mpr
        (fun h => hne_pq ((hq_prime.dvd_iff_eq hp_prime.ne_one).mp h).symm)).pow_left _).pow_right _
    · intro S₁ hS₁ S₂ hS₂ heq
      have hsub₁ := Finset.mem_powerset.mp hS₁
      have hsub₂ := Finset.mem_powerset.mp hS₂
      ext p
      constructor
      · intro hp
        have hprime := Nat.prime_of_mem_primeFactors (hsub₁ hp)
        have hv : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hprime hne0 (Nat.dvd_of_mem_primeFactors (hsub₁ hp))
        have hp_dvd : p ∣ φ S₁ :=
          dvd_trans (dvd_pow_self p hv.ne') (Finset.dvd_prod_of_mem _ hp)
        rw [heq] at hp_dvd
        obtain ⟨q, hq, hpq⟩ := hprime.prime.dvd_finset_prod_iff _ |>.mp hp_dvd
        have hq_prime := Nat.prime_of_mem_primeFactors (hsub₂ hq)
        have hpeq : p = q :=
          ((hq_prime.dvd_iff_eq hprime.ne_one).mp (hprime.dvd_of_dvd_pow hpq)).symm
        exact hpeq ▸ hq
      · intro hp
        have hprime := Nat.prime_of_mem_primeFactors (hsub₂ hp)
        have hv : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hprime hne0 (Nat.dvd_of_mem_primeFactors (hsub₂ hp))
        have hp_dvd : p ∣ φ S₂ :=
          dvd_trans (dvd_pow_self p hv.ne') (Finset.dvd_prod_of_mem _ hp)
        rw [← heq] at hp_dvd
        obtain ⟨q, hq, hpq⟩ := hprime.prime.dvd_finset_prod_iff _ |>.mp hp_dvd
        have hq_prime := Nat.prime_of_mem_primeFactors (hsub₁ hq)
        have hpeq : p = q :=
          ((hq_prime.dvd_iff_eq hprime.ne_one).mp (hprime.dvd_of_dvd_pow hpq)).symm
        exact hpeq ▸ hq
    · intro d hd
      simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hne0 (zero_dvd_iff.mp hdvd)
      let S : Finset ℕ := d.primeFactors
      have hsub : S ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hne0
      refine ⟨S, Finset.mem_powerset.mpr hsub, ?_⟩
      have hfac_eq : ∀ p ∈ S, n.factorization p = d.factorization p := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hndvd_q : ¬ p ∣ n / d := by
          intro hq
          have hp_dvd_gcd : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_dvd_d hq
          rw [hcop.gcd_eq_one] at hp_dvd_gcd
          exact hprime.not_dvd_one hp_dvd_gcd
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hnd0 : n / d ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hne0 hmul.symm
        rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hndvd_q, add_zero]
      dsimp [φ]
      rw [Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])]
      exact (Nat.prod_primeFactors_pow_factorization hd0).symm
  rw [← hsum_powerset, hsum_eq, hsumU]

private lemma v2_one_add_odd_pow_ge {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    1 ≤ (1 + p ^ e).factorization 2 := by
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := hodd
  have hdvd : 2 ∣ 1 + p ^ e := ⟨k + 1, by omega⟩
  have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) hdvd
  omega

private lemma v2_one_add_mod4_eq3_odd {p e : ℕ} (hmod : p % 4 = 3) (hodd : Odd e) :
    2 ≤ (1 + p ^ e).factorization 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have hsq : p ^ 2 % 4 = 1 := by
    have : p % 4 = 3 := hmod
    rw [sq, Nat.mul_mod, this]
  have hpow : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hmod]; decide
  have hdvd4 : 4 ∣ 1 + p ^ (2 * k + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hpow]
  have h2sq : (2 : ℕ) ^ 2 ∣ 1 + p ^ (2 * k + 1) := hdvd4
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h2sq

private lemma v2_one_add_seven_odd {e : ℕ} (hodd : Odd e) :
    3 ≤ (1 + 7 ^ e).factorization 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have hsq : 7 ^ 2 % 8 = 1 := by decide
  have hpow : 7 ^ (2 * k + 1) % 8 = 7 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow]; decide
  have hdvd8 : 8 ∣ 1 + 7 ^ (2 * k + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hpow]
  have h2c : (2 : ℕ) ^ 3 ∣ 1 + 7 ^ (2 * k + 1) := hdvd8
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h2c

private lemma weight_bound_r1413 (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    let r : ℚ := 14 / 13
    let w : ℚ := (1 + 1 / ((p ^ e : ℕ) : ℚ)) / r ^ ((1 + p ^ e).factorization 2)
    (p = 3 → w ≤ (4 / 3) / r ^ 2) ∧
    (p = 5 → w ≤ (6 / 5) / r) ∧
    (p = 11 → w ≤ (12 / 11) / r ^ 2) ∧
    (p = 17 → w ≤ (18 / 17) / r) ∧
    (7 ≤ p → w ≤ 1) := by
  intro r w
  have hr1 : (1 : ℚ) ≤ r := by dsimp [r]; norm_num
  have hv1 : 1 ≤ (1 + p ^ e).factorization 2 := v2_one_add_odd_pow_ge hp hp2 he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rcases Nat.even_or_odd e with hev | hodd
    · have he2 : 2 ≤ e := by obtain ⟨k, hk⟩ := hev; omega
      have hpow : 9 ≤ 3 ^ e := by
        have := Nat.pow_le_pow_right (by omega : 0 < 3) he2; simpa using this
      have hnum : (1 : ℚ) + 1 / ((3 ^ e : ℕ) : ℚ) ≤ 10 / 9 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 9) (show (9 : ℚ) ≤ ((3 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
        linarith
      have hden : r ≤ r ^ (1 + 3 ^ e).factorization 2 := by
        simpa using pow_le_pow_right₀ hr1 hv1
      have hw1 : w ≤ (10 / 9) / r := by
        dsimp [w]
        exact div_le_div₀ (by norm_num) hnum (by dsimp [r]; positivity) hden
      have hcmp : (10 / 9 : ℚ) / r ≤ (4 / 3) / r ^ 2 := by dsimp [r]; norm_num
      exact le_trans hw1 hcmp
    · have hv2 : 2 ≤ (1 + 3 ^ e).factorization 2 := v2_one_add_mod4_eq3_odd (by decide) hodd
      have hpow : 3 ≤ 3 ^ e := by
        have := Nat.pow_le_pow_right (by omega : 0 < 3) he; simpa using this
      have hnum : (1 : ℚ) + 1 / ((3 ^ e : ℕ) : ℚ) ≤ 4 / 3 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) (show (3 : ℚ) ≤ ((3 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
        linarith
      have hden : r ^ 2 ≤ r ^ (1 + 3 ^ e).factorization 2 := pow_le_pow_right₀ hr1 hv2
      dsimp [w]
      exact div_le_div₀ (by norm_num) hnum (by dsimp [r]; positivity) hden
  · rintro rfl
    have hpow : 5 ≤ 5 ^ e := by
      have := Nat.pow_le_pow_right (by omega : 0 < 5) he; simpa using this
    have hnum : (1 : ℚ) + 1 / ((5 ^ e : ℕ) : ℚ) ≤ 6 / 5 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 5) (show (5 : ℚ) ≤ ((5 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
      linarith
    have hden : r ≤ r ^ (1 + 5 ^ e).factorization 2 := by
      simpa using pow_le_pow_right₀ hr1 hv1
    dsimp [w]
    exact div_le_div₀ (by norm_num) hnum (by dsimp [r]; positivity) hden
  · rintro rfl
    rcases Nat.even_or_odd e with hev | hodd
    · have he2 : 2 ≤ e := by obtain ⟨k, hk⟩ := hev; omega
      have hpow : 121 ≤ 11 ^ e := by
        have := Nat.pow_le_pow_right (by omega : 0 < 11) he2; simpa using this
      have hnum : (1 : ℚ) + 1 / ((11 ^ e : ℕ) : ℚ) ≤ 122 / 121 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 121) (show (121 : ℚ) ≤ ((11 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
        linarith
      have hden : r ≤ r ^ (1 + 11 ^ e).factorization 2 := by
        simpa using pow_le_pow_right₀ hr1 hv1
      have hw1 : w ≤ (122 / 121) / r := by
        dsimp [w]
        exact div_le_div₀ (by norm_num) hnum (by dsimp [r]; positivity) hden
      have hcmp : (122 / 121 : ℚ) / r ≤ (12 / 11) / r ^ 2 := by dsimp [r]; norm_num
      exact le_trans hw1 hcmp
    · have hv2 : 2 ≤ (1 + 11 ^ e).factorization 2 := v2_one_add_mod4_eq3_odd (by decide) hodd
      have hpow : 11 ≤ 11 ^ e := by
        have := Nat.pow_le_pow_right (by omega : 0 < 11) he; simpa using this
      have hnum : (1 : ℚ) + 1 / ((11 ^ e : ℕ) : ℚ) ≤ 12 / 11 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 11) (show (11 : ℚ) ≤ ((11 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
        linarith
      have hden : r ^ 2 ≤ r ^ (1 + 11 ^ e).factorization 2 := pow_le_pow_right₀ hr1 hv2
      dsimp [w]
      exact div_le_div₀ (by norm_num) hnum (by dsimp [r]; positivity) hden
  · rintro rfl
    have hpow : 17 ≤ 17 ^ e := by
      have := Nat.pow_le_pow_right (by omega : 0 < 17) he; simpa using this
    have hnum : (1 : ℚ) + 1 / ((17 ^ e : ℕ) : ℚ) ≤ 18 / 17 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 17) (show (17 : ℚ) ≤ ((17 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
      linarith
    have hden : r ≤ r ^ (1 + 17 ^ e).factorization 2 := by
      simpa using pow_le_pow_right₀ hr1 hv1
    dsimp [w]
    exact div_le_div₀ (by norm_num) hnum (by dsimp [r]; positivity) hden
  · intro hp7
    dsimp [w]
    rw [div_le_one (by dsimp [r]; positivity)]
    by_cases hp13 : 13 ≤ p
    · have hpow : 13 ≤ p ^ e := le_trans hp13 (by
        have := Nat.pow_le_pow_right hp.pos he; simpa using this)
      have hnum : (1 : ℚ) + 1 / ((p ^ e : ℕ) : ℚ) ≤ r := by
        dsimp [r]
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 13) (show (13 : ℚ) ≤ ((p ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
        linarith
      have hden : r ≤ r ^ (1 + p ^ e).factorization 2 := by
        simpa using pow_le_pow_right₀ hr1 hv1
      exact le_trans hnum hden
    · have hp_cases : p = 7 ∨ p = 11 := by
        by_contra hnot
        interval_cases p
        · exact hnot (Or.inl rfl)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact hnot (Or.inr rfl)
        · exact absurd hp (by decide)
      rcases hp_cases with rfl | rfl
      · rcases Nat.even_or_odd e with hev | hodd
        · have he2 : 2 ≤ e := by obtain ⟨k, hk⟩ := hev; omega
          have hpow : 49 ≤ 7 ^ e := by
            have := Nat.pow_le_pow_right (by omega : 0 < 7) he2; simpa using this
          have hnum : (1 : ℚ) + 1 / ((7 ^ e : ℕ) : ℚ) ≤ 50 / 49 := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 49) (show (49 : ℚ) ≤ ((7 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
            linarith
          have hden : r ≤ r ^ (1 + 7 ^ e).factorization 2 := by
            simpa using pow_le_pow_right₀ hr1 hv1
          have hcmp : (50 / 49 : ℚ) ≤ r := by dsimp [r]; norm_num
          exact le_trans (le_trans hnum hcmp) hden
        · have hv3 : 3 ≤ (1 + 7 ^ e).factorization 2 := v2_one_add_seven_odd hodd
          have hpow : 7 ≤ 7 ^ e := by
            have := Nat.pow_le_pow_right (by omega : 0 < 7) he; simpa using this
          have hnum : (1 : ℚ) + 1 / ((7 ^ e : ℕ) : ℚ) ≤ 8 / 7 := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 7) (show (7 : ℚ) ≤ ((7 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
            linarith
          have hden : r ^ 3 ≤ r ^ (1 + 7 ^ e).factorization 2 := pow_le_pow_right₀ hr1 hv3
          have hcmp : (8 / 7 : ℚ) ≤ r ^ 3 := by dsimp [r]; norm_num
          exact le_trans (le_trans hnum hcmp) hden
      · rcases Nat.even_or_odd e with hev | hodd
        · have he2 : 2 ≤ e := by obtain ⟨k, hk⟩ := hev; omega
          have hpow : 121 ≤ 11 ^ e := by
            have := Nat.pow_le_pow_right (by omega : 0 < 11) he2; simpa using this
          have hnum : (1 : ℚ) + 1 / ((11 ^ e : ℕ) : ℚ) ≤ 122 / 121 := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 121) (show (121 : ℚ) ≤ ((11 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
            linarith
          have hden : r ≤ r ^ (1 + 11 ^ e).factorization 2 := by
            simpa using pow_le_pow_right₀ hr1 hv1
          have hcmp : (122 / 121 : ℚ) ≤ r := by dsimp [r]; norm_num
          exact le_trans (le_trans hnum hcmp) hden
        · have hv2 : 2 ≤ (1 + 11 ^ e).factorization 2 := v2_one_add_mod4_eq3_odd (by decide) hodd
          have hpow : 11 ≤ 11 ^ e := by
            have := Nat.pow_le_pow_right (by omega : 0 < 11) he; simpa using this
          have hnum : (1 : ℚ) + 1 / ((11 ^ e : ℕ) : ℚ) ≤ 12 / 11 := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 11) (show (11 : ℚ) ≤ ((11 ^ e : ℕ) : ℚ) by exact_mod_cast hpow)
            linarith
          have hden : r ^ 2 ≤ r ^ (1 + 11 ^ e).factorization 2 := pow_le_pow_right₀ hr1 hv2
          have hcmp : (12 / 11 : ℚ) ≤ r ^ 2 := by dsimp [r]; norm_num
          exact le_trans (le_trans hnum hcmp) hden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R2.H3 := by
  intro n hn hv2
  obtain ⟨hpos, hprod⟩ := udiv_prod_eq_two_mul_h3 hn
  have hne0 : n ≠ 0 := hpos.ne'
  have hv2_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hv2_fac : 4 ≤ n.factorization 2 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hne0⟩
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hv2_eq]
    exact Nat.ordProj_dvd n 2
  have hdvd_core : 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
    have h1 : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
      rw [← hprod, add_comm, ← hv2_eq]
      exact Finset.dvd_prod_of_mem _ h2mem
    have h2 : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow_dvd]
    rw [h2] at h1
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
      apply Nat.Coprime.pow_right
      apply Nat.coprime_two_right.mpr
      have h2ev : Even (2 ^ padicValNat 2 n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      obtain ⟨k, hk⟩ := h2ev
      exact ⟨k, by omega⟩
    exact hcop.dvd_of_dvd_mul_left h1
  refine ⟨?_, hdvd_core⟩
  -- Eliminate padicValNat 2 n ∈ {4, 5}
  by_contra hlt6
  have ha45 : n.factorization 2 = 4 ∨ n.factorization 2 = 5 := by omega
  -- 2-adic balance
  have hbal : n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have h1 : (2 * n).factorization 2 = n.factorization 2 + 1 := by
      rw [Nat.factorization_mul (by omega) hne0, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]; omega
    have h2 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    have h2zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2d
      have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left h2p).mp h2d)
    rw [← h1, ← hprod, h2, ← Finset.add_sum_erase _ _ h2mem, h2zero, zero_add]
  -- Rational product = 2
  have hprod_self : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hne0).symm
  have hprod_q : ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
    have h1 : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
      exact_mod_cast hprod
    have h2 : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
      exact_mod_cast hprod_self
    have hdiv : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) /
        (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
      rw [h1, h2]
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
      field_simp
    rw [← Finset.prod_div_distrib] at hdiv
    rw [← hdiv]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_pos : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos)
    push_cast; field_simp; ring
  rw [← Finset.mul_prod_erase _ _ h2mem] at hprod_q
  let r : ℚ := 14 / 13
  let S_odd : Finset ℕ := n.primeFactors.erase 2
  let w : ℕ → ℚ := fun p =>
    (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) / r ^ ((1 + p ^ n.factorization p).factorization 2)
  have hprod_w : ∏ p ∈ S_odd, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      (∏ p ∈ S_odd, w p) * r ^ (n.factorization 2 + 1) := by
    rw [hbal, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    dsimp [w]
    have hr : r ^ (1 + p ^ n.factorization p).factorization 2 ≠ 0 := by dsimp [r]; positivity
    field_simp
  have hw_nn : ∀ p : ℕ, (0 : ℚ) ≤ w p := fun _ => by dsimp [w, r]; positivity
  -- Helper: bound ∏_{p ∈ S_odd.erase q} w p ≤ ((4/3)/r^2) * ((6/5)/r)
  have herase_le : ∀ q : ℕ, q ∈ S_odd → 7 ≤ q →
      ∏ p ∈ S_odd.erase q, w p ≤ ((4 / 3) / r ^ 2) * ((6 / 5) / r) := by
    intro q _ hq7
    let T : Finset ℕ := S_odd.erase q
    let A : Finset ℕ := {3, 5}
    have hsplit : ∏ p ∈ T, w p = (∏ p ∈ T ∩ A, w p) * (∏ p ∈ T \ A, w p) := by
      rw [← Finset.prod_union disjoint_inf_sdiff]
      congr 1; ext p; simp; tauto
    have hrest_le1 : ∏ p ∈ T \ A, w p ≤ 1 := by
      apply Finset.prod_le_one (fun p _ => hw_nn p)
      intro p hp
      have hm := Finset.mem_sdiff.mp hp
      have hodd := Finset.mem_erase.mp (Finset.mem_erase.mp hm.1).2
      have hprime := Nat.prime_of_mem_primeFactors hodd.2
      have hv1 : 1 ≤ n.factorization p := by
        have := Nat.Prime.factorization_pos_of_dvd hprime hne0 (Nat.dvd_of_mem_primeFactors hodd.2)
        omega
      have hp7 : 7 ≤ p := by
        have hne3 : p ≠ 3 := fun h => hm.2 (by simp [A, h])
        have hne5 : p ≠ 5 := fun h => hm.2 (by simp [A, h])
        have := hprime.two_le
        by_contra hlt
        interval_cases p
        · exact hodd.1 rfl
        · exact hne3 rfl
        · exact absurd hprime (by decide)
        · exact hne5 rfl
        · exact absurd hprime (by decide)
      exact (weight_bound_r1413 p (n.factorization p) hprime hodd.1 hv1).2.2.2.2 hp7
    let cap : ℕ → ℚ := fun p => if p = 3 then (4 / 3) / r ^ 2 else (6 / 5) / r
    have hTA_le : ∏ p ∈ T ∩ A, w p ≤ ∏ p ∈ A, cap p := by
      calc ∏ p ∈ T ∩ A, w p
          ≤ ∏ p ∈ T ∩ A, cap p := by
            apply Finset.prod_le_prod (fun p _ => hw_nn p)
            intro p hp
            have hT := (Finset.mem_inter.mp hp).1
            have hA := (Finset.mem_inter.mp hp).2
            have hodd := Finset.mem_erase.mp (Finset.mem_erase.mp hT).2
            have hprime := Nat.prime_of_mem_primeFactors hodd.2
            have hv1 : 1 ≤ n.factorization p := by
              have := Nat.Prime.factorization_pos_of_dvd hprime hne0 (Nat.dvd_of_mem_primeFactors hodd.2)
              omega
            have hwb := weight_bound_r1413 p (n.factorization p) hprime hodd.1 hv1
            have h35 : p = 3 ∨ p = 5 := by simpa [A] using hA
            rcases h35 with rfl | rfl
            · have hcap3 : cap 3 = (4 / 3) / r ^ 2 := if_pos rfl
              rw [hcap3]; exact hwb.1 rfl
            · have hcap5 : cap 5 = (6 / 5) / r := if_neg (by decide : (5 : ℕ) ≠ 3)
              rw [hcap5]; exact hwb.2.1 rfl
        _ ≤ ∏ p ∈ A, cap p := by
            apply prod_le_prod_of_subset_rat Finset.inter_subset_right (fun p _ => by dsimp [cap, r]; split_ifs <;> norm_num)
            intro p hp _
            have h35 : p = 3 ∨ p = 5 := by simpa [A] using hp
            rcases h35 with rfl | rfl <;> dsimp [cap, r] <;> norm_num
    have hcapA : ∏ p ∈ A, cap p = ((4 / 3) / r ^ 2) * ((6 / 5) / r) := by
      dsimp [A, cap]
      rw [Finset.prod_pair (by decide)]
      simp
    rw [hsplit]
    calc (∏ p ∈ T ∩ A, w p) * (∏ p ∈ T \ A, w p)
        ≤ (∏ p ∈ T ∩ A, w p) * 1 := mul_le_mul_of_nonneg_left hrest_le1
            (Finset.prod_nonneg (fun p _ => hw_nn p))
      _ = ∏ p ∈ T ∩ A, w p := mul_one _
      _ ≤ ∏ p ∈ A, cap p := hTA_le
      _ = ((4 / 3) / r ^ 2) * ((6 / 5) / r) := hcapA
  rcases ha45 with ha4 | ha5
  · -- Case a = 4: 17 ∈ S_odd
    have h17_dvd : 17 ∣ n := by
      have h1 : 17 ∣ n / 2 ^ padicValNat 2 n := by
        have : 2 ^ padicValNat 2 n + 1 = 17 := by rw [← hv2_eq, ha4]; norm_num
        rwa [← this]
      exact dvd_trans h1 (Nat.div_dvd_of_dvd h2pow_dvd)
    have h17_mem : 17 ∈ S_odd := by
      refine Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h17_dvd, hne0⟩⟩
    have hv17 : 1 ≤ n.factorization 17 := by
      have := Nat.Prime.factorization_pos_of_dvd (by decide) hne0 h17_dvd
      omega
    have hw17 : w 17 ≤ (18 / 17) / r :=
      (weight_bound_r1413 17 (n.factorization 17) (by decide) (by decide) hv17).2.2.2.1 rfl
    have hprod_le : ∏ p ∈ S_odd, w p ≤ ((18 / 17) / r) * (((4 / 3) / r ^ 2) * ((6 / 5) / r)) := by
      rw [← Finset.mul_prod_erase S_odd w h17_mem]
      exact mul_le_mul hw17 (herase_le 17 h17_mem (by omega))
        (Finset.prod_nonneg (fun p _ => hw_nn p)) (by dsimp [r]; positivity)
    have hodd_eq : ∏ p ∈ S_odd, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 32 / 17 := by
      rw [ha4] at hprod_q
      change (1 + 1 / ((2 ^ 4 : ℕ) : ℚ)) *
        (∏ p ∈ S_odd, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) = 2 at hprod_q
      linarith
    rw [hodd_eq, ha4] at hprod_w
    have hfin : (32 / 17 : ℚ) ≤ (((18 / 17) / r) * (((4 / 3) / r ^ 2) * ((6 / 5) / r))) * r ^ (4 + 1) := by
      rw [hprod_w]
      exact mul_le_mul_of_nonneg_right hprod_le (by dsimp [r]; positivity)
    dsimp [r] at hfin
    norm_num at hfin
  · -- Case a = 5: 11 ∈ S_odd
    have h11_dvd : 11 ∣ n := by
      have h1 : 33 ∣ n / 2 ^ padicValNat 2 n := by
        have : 2 ^ padicValNat 2 n + 1 = 33 := by rw [← hv2_eq, ha5]; norm_num
        rwa [← this]
      exact dvd_trans (by decide : 11 ∣ 33) (dvd_trans h1 (Nat.div_dvd_of_dvd h2pow_dvd))
    have h11_mem : 11 ∈ S_odd := by
      refine Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h11_dvd, hne0⟩⟩
    have hv11 : 1 ≤ n.factorization 11 := by
      have := Nat.Prime.factorization_pos_of_dvd (by decide) hne0 h11_dvd
      omega
    have hw11 : w 11 ≤ (12 / 11) / r ^ 2 :=
      (weight_bound_r1413 11 (n.factorization 11) (by decide) (by decide) hv11).2.2.1 rfl
    have hprod_le : ∏ p ∈ S_odd, w p ≤ ((12 / 11) / r ^ 2) * (((4 / 3) / r ^ 2) * ((6 / 5) / r)) := by
      rw [← Finset.mul_prod_erase S_odd w h11_mem]
      exact mul_le_mul hw11 (herase_le 11 h11_mem (by omega))
        (Finset.prod_nonneg (fun p _ => hw_nn p)) (by dsimp [r]; positivity)
    have hodd_eq : ∏ p ∈ S_odd, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 64 / 33 := by
      rw [ha5] at hprod_q
      change (1 + 1 / ((2 ^ 5 : ℕ) : ℚ)) *
        (∏ p ∈ S_odd, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) = 2 at hprod_q
      linarith
    rw [hodd_eq, ha5] at hprod_w
    have hfin : (64 / 33 : ℚ) ≤ (((12 / 11) / r ^ 2) * (((4 / 3) / r ^ 2) * ((6 / 5) / r))) * r ^ (5 + 1) := by
      rw [hprod_w]
      exact mul_le_mul_of_nonneg_right hprod_le (by dsimp [r]; positivity)
    dsimp [r] at hfin
    norm_num at hfin
