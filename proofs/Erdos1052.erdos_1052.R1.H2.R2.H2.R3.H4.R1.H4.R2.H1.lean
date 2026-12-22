import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2

/-! Proof of `Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H4.R2.H1`. -/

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have hne1 : n ≠ 1 := by
      intro h1
      rw [h1] at hprod
      simp at hprod
    have hne_emp : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨q, hq⟩ := hne_emp
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqne2 : q ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hqodd : Odd q := hqprime.odd_of_ne_two hqne2
    have h2_fac : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := hqodd.pow (n := n.factorization q)
      exact ⟨k + 1, by omega⟩
    have hcard_ge2 : ∃ q2 ∈ n.primeFactors, q2 ≠ q := by
      by_contra hno
      push Not at hno
      have hpf_eq : n.primeFactors = {q} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp => hno p hp, fun hp => hp ▸ hq⟩
      rw [hpf_eq, Finset.prod_singleton] at hprod
      have hneq : n = q ^ n.factorization q := by
        have hself := Nat.prod_factorization_pow_eq_self hn0
        rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hself
        exact hself.symm
      have hqpow : 1 < q ^ n.factorization q := by
        have := hqprime.one_lt
        have he : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hqprime hn0 (Nat.dvd_of_mem_primeFactors hq)
        exact one_lt_pow₀ this he.ne'
      linarith
    obtain ⟨q2, hq2, hq2ne⟩ := hcard_ge2
    have hq2prime : q2.Prime := Nat.prime_of_mem_primeFactors hq2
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
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h1le : 1 ≤ n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2dvd
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro h
    obtain ⟨a, ha⟩ := h2p
    obtain ⟨b, hb⟩ := h
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hfac_dvd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
      rw [← hprod, add_comm]
      exact Finset.dvd_prod_of_mem _ h2mem
    have h2pow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
    have hmul_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow_dvd]
    rw [hmul_eq] at hfac_dvd
    have hnot2 : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
      rw [add_comm]
      exact hodd2
    have hcop : (2 ^ n.factorization 2 + 1).Coprime (2 ^ (n.factorization 2 + 1)) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm.pow_right _
    rw [← hfac2]
    exact hcop.dvd_of_dvd_mul_left hfac_dvd
  · have hsplit : (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
      rw [Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
    have hfac_eq := congrArg (fun x : ℕ => x.factorization 2) hsplit
    have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
    have hne_prod : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      (Finset.prod_pos fun p _ => by positivity).ne'
    rw [Nat.factorization_mul hne1 hne_prod, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd2, zero_add,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm 1] at hfac_eq
    simpa only [Nat.factorization_def _ Nat.prime_two] using hfac_eq
  · intro z hz _ hz2
    have hzdvd : z ∣ n := dvd_trans (dvd_pow_self z (by decide : 2 ≠ 0)) hz2
    have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzdvd, hn0⟩
    have hsplit : (1 + z ^ n.factorization z) *
        ∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p) = 2 * n := by
      rw [Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) hzmem, hprod]
    have hzpow : z ^ n.factorization z ∣ n := Nat.ordProj_dvd n z
    have h2n : 2 * n = z ^ n.factorization z * (2 * (n / z ^ n.factorization z)) := by
      calc
        2 * n = 2 * (z ^ n.factorization z * (n / z ^ n.factorization z)) := by
          rw [Nat.mul_div_cancel' hzpow]
        _ = z ^ n.factorization z * (2 * (n / z ^ n.factorization z)) := by ring
    rw [h2n] at hsplit
    have hcop : (z ^ n.factorization z).Coprime (1 + z ^ n.factorization z) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop.dvd_of_dvd_mul_left ⟨2 * (n / z ^ n.factorization z), hsplit⟩
