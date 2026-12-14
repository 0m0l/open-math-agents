import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4

/-! Proof of `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R4.H1`. -/

-- Credit: @Lexovian

private lemma unitary_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  set U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hmem_n : n ∈ U := by
    simp [U, Nat.mem_divisors, hn0, Nat.div_self hpos]
  have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hdlt⟩, hdvd, hcop⟩
      exact ⟨hdlt.ne, ⟨hdvd, hn0⟩, hcop⟩
    · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hpos, lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) hdne⟩,
        hdvd, hcop⟩
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    have h1 := Finset.add_sum_erase U (fun d => d) hmem_n
    rw [← hproper, hn.1] at h1
    omega
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_mem : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hSsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hfac : f S * f (n.primeFactors \ S) = n := by
      dsimp only [f]
      rw [mul_comm, Finset.prod_sdiff hSsub]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hdvd : f S ∣ n := ⟨f (n.primeFactors \ S), hfac.symm⟩
    have hfpos : 0 < f S := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      conv_lhs => rw [← hfac]
      exact Nat.mul_div_cancel_left _ hfpos
    have hcop : (f S).Coprime (n / f S) := by
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp'.coprime_iff_not_dvd).mpr fun h => hne ((hq'.dvd_iff_eq hp'.ne_one).mp h).symm).pow _ _
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hcop⟩
  have hf_pf : ∀ S, S ⊆ n.primeFactors → (f S).primeFactors = S := by
    intro S hS
    ext p
    have hf0 : f S ≠ 0 := (Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (hS hq)).pos _).ne'
    simp only [Nat.mem_primeFactors, ne_eq, hf0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hqp : p ∣ q := hp.dvd_of_dvd_pow hq
      have hqprime := Nat.prime_of_mem_primeFactors (hS hqS)
      exact ((hqprime.dvd_iff_eq hp.ne_one).mp hqp) ▸ hqS
    · intro hpS
      have hp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpos_e : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0
        (Nat.dvd_of_mem_primeFactors (hS hpS))
      exact ⟨hp, dvd_trans (dvd_pow_self p hpos_e.ne') (Finset.dvd_prod_of_mem _ hpS)⟩
  have hf_inj : ∀ S₁ ∈ n.primeFactors.powerset, ∀ S₂ ∈ n.primeFactors.powerset,
      f S₁ = f S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ h
    rw [← hf_pf S₁ (Finset.mem_powerset.mp hS₁), ← hf_pf S₂ (Finset.mem_powerset.mp hS₂), h]
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    dsimp only [f]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq0 : n / d ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn0 hmul.symm
    have hcongr : ∀ p ∈ d.primeFactors, p ^ n.factorization p = p ^ d.factorization p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hfeq : n.factorization p = d.factorization p := by
        rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
      rw [hfeq]
    rw [Finset.prod_congr rfl hcongr]
    exact Nat.prod_factorization_pow_eq_self hd0
  have hbij : ∑ S ∈ n.primeFactors.powerset, f S = ∑ d ∈ U, d :=
    Finset.sum_nbij f hf_mem hf_inj hf_surj (fun _ _ => rfl)
  rw [← hsumU, ← hbij]
  have hpoa := Finset.prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p)
  simpa [f, add_comm] using hpoa

private lemma add_one_dvd_pow_odd_add_one {x j : ℕ} (hx : 1 ≤ x) :
    x + 1 ∣ x ^ (2 * j + 1) + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : x ^ (2 * (j + 1) + 1) + 1 =
        (x + 1) * ((x - 1) * x ^ (2 * j + 1)) + (x ^ (2 * j + 1) + 1) := by
      have hx1 : (x + 1) * (x - 1) + 1 = x * x := by
        zify [hx]
        ring
      have hpow : x ^ (2 * (j + 1) + 1) = (x * x) * x ^ (2 * j + 1) := by
        ring
      rw [hpow, ← hx1]
      ring
    rw [hstep]
    exact dvd_add (dvd_mul_right _ _) ih

private lemma odd_prime_ratio_le {m b : ℕ} (hb : 0 < b) (hmb : b ≤ m) :
    (1 : ℚ) + 1 / (m : ℚ) ≤ 1 + 1 / (b : ℚ) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hmb' : (b : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmb
  have hdiv : (1 : ℚ) / (m : ℚ) ≤ 1 / (b : ℚ) := one_div_le_one_div_of_le hb' hmb'
  linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4.H1 := by
  intro n hn hS4
  dsimp only
  set a := n.factorization 2
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have hne1 : n ≠ 1 := by intro h1; rw [h1] at hprod; simp at hprod
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hqodd : Odd q := hqprime.odd_of_ne_two (fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hq))
    have h2_fac : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := hqodd.pow (n := n.factorization q)
      exact ⟨k + 1, by omega⟩
    have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
    have hcard_pf : 4 ≤ n.primeFactors.card := le_trans hS4 (Finset.card_le_card hSsub)
    have hcard_ge2 : ∃ q2 ∈ n.primeFactors, q2 ≠ q := by
      by_contra hno
      push Not at hno
      have hpf_sub : n.primeFactors ⊆ {q} := fun p hp => Finset.mem_singleton.mpr (hno p hp)
      have := Finset.card_le_card hpf_sub
      simp at this
      omega
    obtain ⟨q2, hq2, hq2ne⟩ := hcard_ge2
    have hq2prime := Nat.prime_of_mem_primeFactors hq2
    have hq2odd : Odd q2 := hq2prime.odd_of_ne_two (fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hq2))
    have h2_fac2 : 2 ∣ 1 + q2 ^ n.factorization q2 := by
      obtain ⟨k, hk⟩ := hq2odd.pow (n := n.factorization q2)
      exact ⟨k + 1, by omega⟩
    have hsub : ({q, q2} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4_prod : 4 ∣ 2 * n := by
      rw [← hprod]
      have hmul4 : 4 ∣ (1 + q ^ n.factorization q) * (1 + q2 ^ n.factorization q2) :=
        mul_dvd_mul h2_fac h2_fac2
      have hpair : (1 + q ^ n.factorization q) * (1 + q2 ^ n.factorization q2) =
          ∏ p ∈ ({q, q2} : Finset ℕ), (1 + p ^ n.factorization p) :=
        (Finset.prod_pair (f := fun p => 1 + p ^ n.factorization p) hq2ne.symm).symm
      rw [hpair] at hmul4
      exact dvd_trans hmul4 (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    obtain ⟨m, hm⟩ := h4_prod
    exact hodd ⟨m, by omega⟩
  have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2dvd
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hodd2a : ¬ 2 ∣ 1 + 2 ^ a := by
    have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro h
    obtain ⟨x, hx⟩ := h2p
    obtain ⟨y, hy⟩ := h
    omega
  have hdvd_2a1 : 2 ^ a + 1 ∣ n / 2 ^ a := by
    have hfac_dvd : 2 ^ a + 1 ∣ 2 * n := by
      rw [← hprod, add_comm]
      exact Finset.dvd_prod_of_mem _ h2mem
    have h2pow_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
    have hmul_eq : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow_dvd]
    rw [hmul_eq] at hfac_dvd
    have hnot2 : ¬ 2 ∣ 2 ^ a + 1 := by rw [add_comm]; exact hodd2a
    have hcop : (2 ^ a + 1).Coprime (2 ^ (a + 1)) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm.pow_right _
    exact hcop.dvd_of_dvd_mul_left hfac_dvd
  have hsum2 : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = a + 1 := by
    have hsplit : (1 + 2 ^ a) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
      rw [Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
    have hfac_eq := congrArg (fun x : ℕ => x.factorization 2) hsplit
    have hne1 : 1 + 2 ^ a ≠ 0 := by positivity
    have hne_prod : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      (Finset.prod_pos fun p _ => by positivity).ne'
    rw [Nat.factorization_mul hne1 hne_prod, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd2a, zero_add,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm 1] at hfac_eq
    exact hfac_eq
  have hterm_pos : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hpmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hp_odd : Odd p := (Nat.prime_of_mem_primeFactors hpmem).odd_of_ne_two (Finset.ne_of_mem_erase hp)
    have h2p : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := hp_odd.pow (n := n.factorization p)
      exact ⟨k + 1, by omega⟩
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) h2p
  have hcard_le : (n.primeFactors.erase 2).card ≤ a + 1 := by
    calc
      (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum hterm_pos
      _ = a + 1 := hsum2
  have hdvd_fermat : 2 ^ (2 ^ a.factorization 2) + 1 ∣ n / 2 ^ a := by
    set k := a.factorization 2
    set m := a / 2 ^ k
    have h2k_dvd : 2 ^ k ∣ a := Nat.ordProj_dvd a 2
    have ham : 2 ^ k * m = a := Nat.mul_div_cancel' h2k_dvd
    have hm_odd : Odd m := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨r, hr⟩ := hnot
      have h2k1 : 2 ^ (k + 1) ∣ a := ⟨r, by rw [← ham, hr, pow_succ]; ring⟩
      have hle : k + 1 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2k1
      omega
    obtain ⟨j, hj⟩ := hm_odd
    have h1 : 2 ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
      have hpow : 2 ^ a = (2 ^ (2 ^ k)) ^ (2 * j + 1) := by
        rw [← pow_mul, ← hj, ham]
      rw [hpow]
      exact add_one_dvd_pow_odd_add_one (Nat.one_le_pow _ _ (by omega))
    exact h1.trans hdvd_2a1
  refine ⟨?_, hdvd_fermat, hcard_le⟩
  have hS_sub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨h.2.1, h.1⟩
  have h4le_er : 4 ≤ (n.primeFactors.erase 2).card := le_trans hS4 (Finset.card_le_card hS_sub)
  have ha3 : 3 ≤ a := by omega
  by_contra hlt5
  have ha_cases : a = 3 ∨ a = 4 := by omega
  rcases ha_cases with ha3eq | ha4eq
  · -- Case a = 3: 9 = 3^2 ∣ n, so 3 ∉ S, hence (n.primeFactors.erase 2).card ≥ 5, contradiction!
    have h9 : 9 ∣ n := by
      have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
      rw [ha3eq] at hdvd_2a1 h2a_dvd
      exact dvd_trans hdvd_2a1 (Nat.div_dvd_of_dvd h2a_dvd)
    have h3dvd : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) h9
    have h3mem : 3 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h3dvd, hn0⟩⟩
    have h3fac : 2 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9
    have h3notS : 3 ∉ S := by
      intro h3S
      have := (Finset.mem_filter.mp h3S).2.2
      omega
    have hins : insert 3 S ⊆ n.primeFactors.erase 2 := Finset.insert_subset h3mem hS_sub
    have hcard5 : 5 ≤ (n.primeFactors.erase 2).card := by
      have := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem h3notS] at this
      omega
    omega
  · -- Case a = 4: 17 ∣ n and ∏_{p ∈ T} (1 + 1/p^{e_p}) ≥ 16/9, contradicting upper bound!
    have h17_dvd : 17 ∣ n := by
      have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
      rw [ha4eq] at hdvd_2a1 h2a_dvd
      exact dvd_trans hdvd_2a1 (Nat.div_dvd_of_dvd h2a_dvd)
    have h17mem : 17 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h17_dvd, hn0⟩⟩
    set T := (n.primeFactors.erase 2).erase 17
    have hT_card_add : T.card + 1 = (n.primeFactors.erase 2).card := Finset.card_erase_add_one h17mem
    -- Rational product identity: ∏_{p ∈ n.primeFactors} (1 + 1 / p^{e_p}) = 2
    have hq_prod : ∏ p ∈ n.primeFactors, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
      have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
      have hcast_prod : ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ) = 2 * (n : ℚ) := by
        have := congrArg (fun x : ℕ => (x : ℚ)) hprod
        simpa using this
      have hcast_self : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
        have := congrArg (fun x : ℕ => (x : ℚ)) hself
        simpa using this
      have hn_qpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
      have hmul_q : (∏ p ∈ n.primeFactors, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) * (n : ℚ) =
          2 * (n : ℚ) := by
        conv_lhs => rw [← hcast_self, ← Finset.prod_mul_distrib]
        have hcongr : ∏ p ∈ n.primeFactors,
            (((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) * ((p ^ n.factorization p : ℕ) : ℚ)) =
            ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpp : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
            exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
          rw [add_mul, one_mul, div_mul_cancel₀ 1 hpp.ne']
          push_cast
          ring
        rw [hcongr, hcast_prod]
      exact mul_right_cancel₀ hn_qpos.ne' hmul_q
    have hsplit_q : ((1 : ℚ) + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
        (((1 : ℚ) + 1 / ((17 ^ n.factorization 17 : ℕ) : ℚ)) *
          ∏ p ∈ T, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) = 2 := by
      rw [Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h17mem,
        Finset.mul_prod_erase n.primeFactors (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h2mem, hq_prod]
    have h2_val : ((1 : ℚ) + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) = 17 / 16 := by
      have : n.factorization 2 = 4 := ha4eq
      rw [this]
      norm_num
    have h17_e : 1 ≤ n.factorization 17 :=
      Nat.Prime.factorization_pos_of_dvd (by norm_num) hn0 h17_dvd
    have h17_le : ((1 : ℚ) + 1 / ((17 ^ n.factorization 17 : ℕ) : ℚ)) ≤ 18 / 17 := by
      have h17pow : 17 ≤ 17 ^ n.factorization 17 := by
        calc 17 = 17 ^ 1 := (pow_one 17).symm
        _ ≤ 17 ^ n.factorization 17 := Nat.pow_le_pow_right (by omega) h17_e
      have := odd_prime_ratio_le (by omega : 0 < 17) h17pow
      linarith
    have hT_prod_pos : (0 : ℚ) < ∏ p ∈ T, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) :=
      Finset.prod_pos fun p _ => by positivity
    have hT_ge : (16 : ℚ) / 9 ≤ ∏ p ∈ T, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) := by
      rw [h2_val] at hsplit_q
      have hprod_ge : ((17 : ℚ) / 16) * (((18 : ℚ) / 17) *
          ∏ p ∈ T, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) ≥ 2 := by
        nlinarith [h17_le, hT_prod_pos, hsplit_q]
      linarith
    have hT_cases : T.card = 3 ∨ T.card = 4 := by omega
    rcases hT_cases with hT3 | hT4
    · -- T.card = 3: all 4 elements of erase 2 are in S, so e_p = 1 for all p ∈ T!
      have hS_eq : S = n.primeFactors.erase 2 :=
        Finset.eq_of_subset_of_card_le hS_sub (by omega)
      have he1 : ∀ p ∈ T, n.factorization p = 1 := by
        intro p hp
        have hp_er : p ∈ n.primeFactors.erase 2 := Finset.mem_of_mem_erase hp
        rw [← hS_eq] at hp_er
        exact (Finset.mem_filter.mp hp_er).2.2
      have h17_e1 : n.factorization 17 = 1 := by
        have h17S : 17 ∈ S := hS_eq ▸ h17mem
        exact (Finset.mem_filter.mp h17S).2.2
      have hsumT : ∑ p ∈ T, (1 + p).factorization 2 = 4 := by
        have hsp := Finset.add_sum_erase (n.primeFactors.erase 2)
          (fun p => (1 + p ^ n.factorization p).factorization 2) h17mem
        rw [hsum2, ha4eq, h17_e1] at hsp
        have hv17 : (1 + 17 ^ 1).factorization 2 = 1 := by
          have : 1 + 17 ^ 1 = 2 * 9 := by norm_num
          rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 9)]
        have hcongr : ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2 =
            ∑ p ∈ T, (1 + p).factorization 2 :=
          Finset.sum_congr rfl fun p hp => by rw [he1 p hp, pow_one]
        rw [hv17, hcongr] at hsp
        omega
      have hnot7 : 7 ∉ T := by
        intro h7
        have hsp := Finset.add_sum_erase T (fun p => (1 + p).factorization 2) h7
        rw [hsumT] at hsp
        have hv7 : (1 + 7).factorization 2 = 3 := by
          have : 1 + 7 = 2 ^ 3 := by norm_num
          rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        have hrest : (T.erase 7).card ≤ ∑ p ∈ T.erase 7, (1 + p).factorization 2 := by
          calc
            (T.erase 7).card = ∑ _p ∈ T.erase 7, 1 := by simp
            _ ≤ ∑ p ∈ T.erase 7, (1 + p).factorization 2 := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpT := Finset.mem_of_mem_erase hp
              have h1 := hterm_pos p (Finset.mem_of_mem_erase hpT)
              rw [he1 p hpT, pow_one] at h1
              exact h1
        have hcard2 : (T.erase 7).card + 1 = T.card := Finset.card_erase_add_one h7
        omega
      have hT_prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 7 ∧ p ≠ 17 := by
        intro p hp
        have hp_er := Finset.mem_of_mem_erase hp
        exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_er),
          Finset.ne_of_mem_erase hp_er, fun h => hnot7 (h ▸ hp), Finset.ne_of_mem_erase hp⟩
      by_cases h3T : 3 ∈ T
      · -- 3 ∈ T: then no other p ∈ T has p % 4 = 3 (so 11 ∉ T), hence all p ∈ T \ {3, 5} have p ≥ 13!
        have hnot11 : 11 ∉ T := by
          intro h11
          have h11ne3 : (11 : ℕ) ≠ 3 := by decide
          have h11_er : 11 ∈ T.erase 3 := Finset.mem_erase.mpr ⟨h11ne3, h11⟩
          have hsp1 := Finset.add_sum_erase T (fun p => (1 + p).factorization 2) h3T
          have hsp2 := Finset.add_sum_erase (T.erase 3) (fun p => (1 + p).factorization 2) h11_er
          have hv3 : (1 + 3).factorization 2 = 2 := by
            have : 1 + 3 = 2 ^ 2 := by norm_num
            rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          have hv11 : (1 + 11).factorization 2 = 2 := by
            have : 1 + 11 = 2 ^ 2 * 3 := by norm_num
            rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
          have hrest : ((T.erase 3).erase 11).card ≤
              ∑ p ∈ (T.erase 3).erase 11, (1 + p).factorization 2 := by
            calc
              ((T.erase 3).erase 11).card = ∑ _p ∈ (T.erase 3).erase 11, 1 := by simp
              _ ≤ ∑ p ∈ (T.erase 3).erase 11, (1 + p).factorization 2 := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpT := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
                have h1 := hterm_pos p (Finset.mem_of_mem_erase hpT)
                rw [he1 p hpT, pow_one] at h1
                exact h1
          have hc1 : (T.erase 3).card + 1 = T.card := Finset.card_erase_add_one h3T
          have hc2 : ((T.erase 3).erase 11).card + 1 = (T.erase 3).card := Finset.card_erase_add_one h11_er
          omega
        -- Every p ∈ T.erase 3 has p ≥ 5, and at most one is 5; all others are ≥ 13!
        set T1 := T.erase 3
        have hT1_card : T1.card = 2 := by
          have h : T1.card + 1 = T.card := Finset.card_erase_add_one h3T
          omega
        have hT1_bound : ∏ p ∈ T1, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
            (6 / 5 : ℚ) * (14 / 13) := by
          by_cases h5T1 : 5 ∈ T1
          · have hsp := Finset.mul_prod_erase T1
              (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h5T1
            have hT2_card : (T1.erase 5).card = 1 := by
              have := Finset.card_erase_add_one h5T1; omega
            have h5val : ((1 : ℚ) + 1 / ((5 ^ n.factorization 5 : ℕ) : ℚ)) = 6 / 5 := by
              rw [he1 5 (Finset.mem_of_mem_erase h5T1)]; norm_num
            have hrest_le : ∏ p ∈ T1.erase 5, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
                ∏ _p ∈ T1.erase 5, ((14 : ℚ) / 13) := by
              refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
              have hpT1 := Finset.mem_of_mem_erase hp
              have hpT := Finset.mem_of_mem_erase hpT1
              have ⟨hp_pr, hne2, hne7, _⟩ := hT_prime p hpT
              have hne3 : p ≠ 3 := Finset.ne_of_mem_erase hpT1
              have hne5 : p ≠ 5 := Finset.ne_of_mem_erase hp
              have hne11 : p ≠ 11 := fun h => hnot11 (h ▸ hpT)
              have hp13 : 13 ≤ p := by
                by_contra hlt
                interval_cases p <;> norm_num at hp_pr <;> contradiction
              rw [he1 p hpT, pow_one]
              have := odd_prime_ratio_le (by omega : 0 < 13) hp13
              linarith
            rw [Finset.prod_const, hT2_card, pow_one] at hrest_le
            rw [← hsp, h5val]
            nlinarith
          · have hrest_le : ∏ p ∈ T1, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
                ∏ _p ∈ T1, ((14 : ℚ) / 13) := by
              refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
              have hpT := Finset.mem_of_mem_erase hp
              have ⟨hp_pr, hne2, hne7, _⟩ := hT_prime p hpT
              have hne3 : p ≠ 3 := Finset.ne_of_mem_erase hp
              have hne5 : p ≠ 5 := fun h => h5T1 (h ▸ hp)
              have hne11 : p ≠ 11 := fun h => hnot11 (h ▸ hpT)
              have hp13 : 13 ≤ p := by
                by_contra hlt
                interval_cases p <;> norm_num at hp_pr <;> contradiction
              rw [he1 p hpT, pow_one]
              have := odd_prime_ratio_le (by omega : 0 < 13) hp13
              linarith
            rw [Finset.prod_const, hT1_card] at hrest_le
            linarith [hrest_le]
        have hsp3 := Finset.mul_prod_erase T
          (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h3T
        have h3val : ((1 : ℚ) + 1 / ((3 ^ n.factorization 3 : ℕ) : ℚ)) = 4 / 3 := by
          rw [he1 3 h3T]; norm_num
        rw [← hsp3, h3val] at hT_ge
        nlinarith [hT1_bound, hT_ge]
      · -- 3 ∉ T: at most one is 5, all others are ≥ 11!
        by_cases h5T : 5 ∈ T
        · have hsp5 := Finset.mul_prod_erase T
            (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h5T
          have hT1_card : (T.erase 5).card = 2 := by
            have := Finset.card_erase_add_one h5T; omega
          have h5val : ((1 : ℚ) + 1 / ((5 ^ n.factorization 5 : ℕ) : ℚ)) = 6 / 5 := by
            rw [he1 5 h5T]; norm_num
          have hrest_le : ∏ p ∈ T.erase 5, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
              ∏ _p ∈ T.erase 5, ((12 : ℚ) / 11) := by
            refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
            have hpT := Finset.mem_of_mem_erase hp
            have ⟨hp_pr, hne2, hne7, _⟩ := hT_prime p hpT
            have hne3 : p ≠ 3 := fun h => h3T (h ▸ hpT)
            have hne5 : p ≠ 5 := Finset.ne_of_mem_erase hp
            have hp11 : 11 ≤ p := by
              by_contra hlt
              interval_cases p <;> norm_num at hp_pr <;> contradiction
            rw [he1 p hpT, pow_one]
            have := odd_prime_ratio_le (by omega : 0 < 11) hp11
            linarith
          rw [Finset.prod_const, hT1_card] at hrest_le
          rw [← hsp5, h5val] at hT_ge
          nlinarith [hrest_le, hT_ge]
        · have hrest_le : ∏ p ∈ T, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
              ∏ _p ∈ T, ((12 : ℚ) / 11) := by
            refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
            have ⟨hp_pr, hne2, hne7, _⟩ := hT_prime p hp
            have hne3 : p ≠ 3 := fun h => h3T (h ▸ hp)
            have hne5 : p ≠ 5 := fun h => h5T (h ▸ hp)
            have hp11 : 11 ≤ p := by
              by_contra hlt
              interval_cases p <;> norm_num at hp_pr <;> contradiction
            rw [he1 p hp, pow_one]
            have := odd_prime_ratio_le (by omega : 0 < 11) hp11
            linarith
          rw [Finset.prod_const, hT3] at hrest_le
          linarith [hrest_le, hT_ge]
    · -- T.card = 4: every p ∈ erase 2 has v_2(1 + p^{e_p}) = 1!
      have hv1 : ∀ p ∈ T, (1 + p ^ n.factorization p).factorization 2 = 1 := by
        intro p hp
        have hper := Finset.mem_of_mem_erase hp
        have hsp := Finset.add_sum_erase (n.primeFactors.erase 2)
          (fun q => (1 + q ^ n.factorization q).factorization 2) hper
        rw [hsum2, ha4eq] at hsp
        have hrest : ((n.primeFactors.erase 2).erase p).card ≤
            ∑ q ∈ (n.primeFactors.erase 2).erase p, (1 + q ^ n.factorization q).factorization 2 := by
          calc
            ((n.primeFactors.erase 2).erase p).card =
                ∑ _q ∈ (n.primeFactors.erase 2).erase p, 1 := by simp
            _ ≤ ∑ q ∈ (n.primeFactors.erase 2).erase p, (1 + q ^ n.factorization q).factorization 2 :=
                  Finset.sum_le_sum fun q hq => hterm_pos q (Finset.mem_of_mem_erase hq)
        have hc : ((n.primeFactors.erase 2).erase p).card + 1 = (n.primeFactors.erase 2).card :=
          Finset.card_erase_add_one hper
        have hge := hterm_pos p hper
        omega
      have hge_non35 : ∀ p ∈ T, p ≠ 3 → p ≠ 5 → 13 ≤ p ^ n.factorization p := by
        intro p hp hne3 hne5
        have hp_er := Finset.mem_of_mem_erase hp
        have hp_pf := Finset.mem_of_mem_erase hp_er
        have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
        have hne2 := Finset.ne_of_mem_erase hp_er
        have he_pos : 1 ≤ n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp_pr hn0 (Nat.dvd_of_mem_primeFactors hp_pf)
        by_cases hp13 : 13 ≤ p
        · calc 13 ≤ p := hp13
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_pr.pos he_pos
        · have hp7_or_11 : p = 7 ∨ p = 11 := by
            interval_cases p <;> norm_num at hp_pr <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
          rcases hp7_or_11 with rfl | rfl
          · have he2 : 2 ≤ n.factorization 7 := by
              by_contra hlt
              have heq1 : n.factorization 7 = 1 := by omega
              have hv := hv1 7 hp
              rw [heq1] at hv
              have : (1 + 7 ^ 1).factorization 2 = 3 := by
                have : 1 + 7 ^ 1 = 2 ^ 3 := by norm_num
                rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
              omega
            calc 13 ≤ 7 ^ 2 := by norm_num
            _ ≤ 7 ^ n.factorization 7 := Nat.pow_le_pow_right (by omega) he2
          · have he2 : 2 ≤ n.factorization 11 := by
              by_contra hlt
              have heq1 : n.factorization 11 = 1 := by omega
              have hv := hv1 11 hp
              rw [heq1] at hv
              have : (1 + 11 ^ 1).factorization 2 = 2 := by
                have : 1 + 11 ^ 1 = 2 ^ 2 * 3 := by norm_num
                rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
                  Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
                  Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
              omega
            calc 13 ≤ 11 ^ 2 := by norm_num
            _ ≤ 11 ^ n.factorization 11 := Nat.pow_le_pow_right (by omega) he2
      have hge_3 : 3 ∈ T → 9 ≤ 3 ^ n.factorization 3 := by
        intro h3
        have h3pf := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3)
        have he_pos : 1 ≤ n.factorization 3 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn0 (Nat.dvd_of_mem_primeFactors h3pf)
        have he2 : 2 ≤ n.factorization 3 := by
          by_contra hlt
          have heq1 : n.factorization 3 = 1 := by omega
          have hv := hv1 3 h3
          rw [heq1] at hv
          have : (1 + 3 ^ 1).factorization 2 = 2 := by
            have : 1 + 3 ^ 1 = 2 ^ 2 := by norm_num
            rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          omega
        calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by omega) he2
      -- Bound every factor by (6/5) if p=5, (10/9) if p=3, (14/13) otherwise!
      -- Even simpler: split on 5 ∈ T and 3 ∈ T, since every remaining element is ≤ 14/13!
      have hrest_le_fn : ∀ U : Finset ℕ, U ⊆ T → 3 ∉ U → 5 ∉ U →
          ∏ p ∈ U, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤ ((14 : ℚ) / 13) ^ U.card := by
        intro U hU h3U h5U
        calc
          ∏ p ∈ U, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))
              ≤ ∏ _p ∈ U, ((14 : ℚ) / 13) := by
                refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
                have h13 := hge_non35 p (hU hp) (fun h => h3U (h ▸ hp)) (fun h => h5U (h ▸ hp))
                have := odd_prime_ratio_le (by omega : 0 < 13) h13
                linarith
          _ = ((14 : ℚ) / 13) ^ U.card := Finset.prod_const _
      have h5_factor : 5 ∈ T → ((1 : ℚ) + 1 / ((5 ^ n.factorization 5 : ℕ) : ℚ)) ≤ 6 / 5 := by
        intro h5
        have h5pf := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5)
        have he_pos : 1 ≤ n.factorization 5 :=
          Nat.Prime.factorization_pos_of_dvd (by norm_num) hn0 (Nat.dvd_of_mem_primeFactors h5pf)
        have h5p : 5 ≤ 5 ^ n.factorization 5 := by
          calc 5 = 5 ^ 1 := (pow_one 5).symm
          _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by omega) he_pos
        have := odd_prime_ratio_le (by omega : 0 < 5) h5p
        linarith
      have h3_factor : 3 ∈ T → ((1 : ℚ) + 1 / ((3 ^ n.factorization 3 : ℕ) : ℚ)) ≤ 10 / 9 := by
        intro h3
        have := odd_prime_ratio_le (by omega : 0 < 9) (hge_3 h3)
        linarith
      by_cases h5T : 5 ∈ T <;> by_cases h3T : 3 ∈ T
      · have h3_er : 3 ∈ T.erase 5 := Finset.mem_erase.mpr ⟨by decide, h3T⟩
        have hsp1 := Finset.mul_prod_erase T (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h5T
        have hsp2 := Finset.mul_prod_erase (T.erase 5) (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h3_er
        have hc1 : (T.erase 5).card = 3 := by have := Finset.card_erase_add_one h5T; omega
        have hc2 : ((T.erase 5).erase 3).card = 2 := by have := Finset.card_erase_add_one h3_er; omega
        have hrest := hrest_le_fn ((T.erase 5).erase 3)
          (fun p hp => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
          (Finset.notMem_erase 3 _)
          (fun h => Finset.notMem_erase 5 T (Finset.mem_of_mem_erase h))
        rw [hc2] at hrest
        have hf5 := h5_factor h5T
        have hf3 := h3_factor h3T
        have hp_pos1 : (0 : ℚ) ≤ ∏ p ∈ (T.erase 5).erase 3, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) :=
          Finset.prod_nonneg fun _ _ => by positivity
        have hp_pos2 : (0 : ℚ) ≤ 1 + 1 / ((3 ^ n.factorization 3 : ℕ) : ℚ) := by positivity
        rw [← hsp1, ← hsp2] at hT_ge
        have hmul1 : (1 + 1 / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
            ∏ p ∈ (T.erase 5).erase 3, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
            (10 / 9) * ((14 : ℚ) / 13) ^ 2 := by
          exact mul_le_mul hf3 hrest hp_pos1 (by norm_num)
        have hmul2 : (1 + 1 / ((5 ^ n.factorization 5 : ℕ) : ℚ)) *
            ((1 + 1 / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
              ∏ p ∈ (T.erase 5).erase 3, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) ≤
            (6 / 5) * ((10 / 9) * ((14 : ℚ) / 13) ^ 2) := by
          exact mul_le_mul hf5 hmul1 (mul_nonneg hp_pos2 hp_pos1) (by norm_num)
        linarith
      · have hsp1 := Finset.mul_prod_erase T (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h5T
        have hc1 : (T.erase 5).card = 3 := by have := Finset.card_erase_add_one h5T; omega
        have hrest := hrest_le_fn (T.erase 5) (Finset.erase_subset 5 T)
          (fun h => h3T (Finset.mem_of_mem_erase h)) (Finset.notMem_erase 5 T)
        rw [hc1] at hrest
        have hf5 := h5_factor h5T
        have hp_pos1 : (0 : ℚ) ≤ ∏ p ∈ T.erase 5, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) :=
          Finset.prod_nonneg fun _ _ => by positivity
        rw [← hsp1] at hT_ge
        have hmul1 : (1 + 1 / ((5 ^ n.factorization 5 : ℕ) : ℚ)) *
            ∏ p ∈ T.erase 5, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
            (6 / 5) * ((14 : ℚ) / 13) ^ 3 :=
          mul_le_mul hf5 hrest hp_pos1 (by norm_num)
        linarith
      · have hsp1 := Finset.mul_prod_erase T (fun p => ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h3T
        have hc1 : (T.erase 3).card = 3 := by have := Finset.card_erase_add_one h3T; omega
        have hrest := hrest_le_fn (T.erase 3) (Finset.erase_subset 3 T)
          (Finset.notMem_erase 3 T) (fun h => h5T (Finset.mem_of_mem_erase h))
        rw [hc1] at hrest
        have hf3 := h3_factor h3T
        have hp_pos1 : (0 : ℚ) ≤ ∏ p ∈ T.erase 3, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) :=
          Finset.prod_nonneg fun _ _ => by positivity
        rw [← hsp1] at hT_ge
        have hmul1 : (1 + 1 / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
            ∏ p ∈ T.erase 3, ((1 : ℚ) + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
            (10 / 9) * ((14 : ℚ) / 13) ^ 3 :=
          mul_le_mul hf3 hrest hp_pos1 (by norm_num)
        linarith
      · have hrest := hrest_le_fn T (Finset.Subset.refl T) h3T h5T
        rw [hT4] at hrest
        linarith
