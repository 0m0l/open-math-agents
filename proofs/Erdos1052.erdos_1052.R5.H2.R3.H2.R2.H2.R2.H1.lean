import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H2_R2

/-!
# Deficient Cofactor Completion Identity for Odd Primary Components

For a unitary perfect number `n` and an odd prime `q ≥ 5` dividing `n`, write
`x = q ^ v_q(n)` and `m = n / x`. Since `m` and `x` are coprime and `2 ∤ x`,
we have `0 < m`, `v_2(m) = v_2(n)`, `m.Coprime x`, and splitting the unitary
divisor product `∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 * n` at `q` gives
`s * (1 + x) = 2 * m * x`, i.e., `(2 * m - s) * x = s`, where
`s = ∏ p ∈ m.primeFactors, (1 + p ^ v_p(m))`. Consequently `s < 2 * m`,
`(2 * m - s) ∣ s`, and `s / (2 * m - s) = x`.
-/

-- Credit: @longvvy

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H2_R2.H1 := by
  intro n q hn hq hq5 hqdvd
  set x := q ^ n.factorization q
  set m := n / x
  set s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  have hn0 : n ≠ 0 := hn.2.ne'
  have hqpos : 0 < n.factorization q :=
    (hq.dvd_iff_one_le_factorization hn0).mp hqdvd
  have hxdvd : x ∣ n := Nat.ordProj_dvd n q
  have hx0 : x ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hm_mul : m * x = n := Nat.div_mul_cancel hxdvd
  have hm0 : m ≠ 0 := by
    intro hmz
    rw [hmz, zero_mul] at hm_mul
    exact hn0 hm_mul.symm
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hqnotm : ¬ q ∣ m := by
    intro hqm
    have hdvd_next : q ^ (n.factorization q + 1) ∣ n := by
      rw [pow_succ']
      have h := mul_dvd_mul_right hqm x
      rwa [hm_mul] at h
    have hle := (hq.pow_dvd_iff_le_factorization hn0).mp hdvd_next
    omega
  have hcop_qm : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hqnotm).symm
  have hcop_mx : m.Coprime x := hcop_qm.pow_right _
  have h2notx : ¬ 2 ∣ x := fun hd => by
    have := Nat.prime_two.dvd_of_dvd_pow hd
    have := (Nat.dvd_prime hq).mp this
    omega
  have hv2 : padicValNat 2 m = padicValNat 2 n := by
    rw [← Nat.factorization_def m Nat.prime_two, ← Nat.factorization_def n Nat.prime_two,
      ← hm_mul, Nat.factorization_mul hm0 hx0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2notx, add_zero]
  have hxpf : x.primeFactors = {q} := Nat.primeFactors_prime_pow hqpos.ne' hq
  have hnpf : n.primeFactors = insert q m.primeFactors := by
    rw [← hm_mul, Nat.primeFactors_mul hm0 hx0, hxpf, Finset.union_comm, Finset.singleton_union]
  have hqnotmem : q ∉ m.primeFactors := fun hm => hqnotm (Nat.dvd_of_mem_primeFactors hm)
  have hfac_m : ∀ p ∈ m.primeFactors, n.factorization p = m.factorization p := by
    intro p hp
    have hne : p ≠ q := fun he => hqnotmem (he ▸ hp)
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpnotx : ¬ p ∣ x := fun hd => hne (((Nat.dvd_prime hq).mp (hpP.dvd_of_dvd_pow hd)).resolve_left hpP.ne_one)
    rw [← hm_mul, Nat.factorization_mul hm0 hx0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpnotx, add_zero]
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hs_eq : s * (1 + x) = 2 * m * x := by
    have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = (1 + x) * s := by
      rw [hnpf, Finset.prod_insert hqnotmem]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfac_m p hp]
    rw [hsplit, ← hm_mul] at hbal
    linarith
  have hs_pos : 0 < s := Finset.prod_pos fun _ _ => by positivity
  have hs_lt : s < 2 * m := by
    have hmul_lt : s * x < 2 * m * x := by linarith [hs_eq]
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hsub_mul : (2 * m - s) * x = s := by
    have hadd : s * x + s = 2 * m * x := by linarith [hs_eq]
    rw [Nat.sub_mul]
    omega
  have hdvd_s : (2 * m - s) ∣ s := ⟨x, hsub_mul.symm⟩
  have hdiv_s : s / (2 * m - s) = x :=
    Nat.div_eq_of_eq_mul_right (by omega) hsub_mul.symm
  exact ⟨hmpos, hv2, hcop_mx, hs_lt, hdvd_s, hdiv_s⟩
