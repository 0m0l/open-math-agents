import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H1_R1

-- Credit: @longvvy

/-!
# 2-adic valuation bound from the unitary divisor product

For any unitary perfect number `n`, `2 * n = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)`.
Taking `factorization 2` of both sides, the `p = 2` factor is odd and contributes `0`,
while splitting the remaining odd primes by `n.factorization p = 1` vs `≠ 1` bounds `n.factorization 2`.
-/

namespace OMA.Proof.Erdos1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H1_R1_H3

open Finset

private lemma unitary_divisor_sum_eq_prod {n : ℕ} (hn0 : 0 < n) :
    (∑ d ∈ {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}, d) =
      ∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1) := by
  classical
  let S := n.primeFactors
  let f : ℕ → ℕ := fun q => q ^ n.factorization q
  let U := {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}
  have hprod_n : ∏ q ∈ S, f q = n := Nat.prod_factorization_pow_eq_self hn0.ne'
  have hmem_dvd : ∀ T ⊆ S, ∀ q ∈ S, q ∣ (∏ r ∈ T, f r) ↔ q ∈ T := by
    intro T hTS q hqS
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqS
    constructor
    · intro hqd
      obtain ⟨r, hrT, hqr⟩ := (hq_prime.prime.dvd_finsetProd_iff f).mp hqd
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (hTS hrT)
      have hqr' : q ∣ r := hq_prime.prime.dvd_of_dvd_pow hqr
      rcases hr_prime.eq_one_or_self_of_dvd q hqr' with h1 | rfl
      · exact absurd h1 hq_prime.ne_one
      · exact hrT
    · intro hqT
      have hpos : 0 < n.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hq_prime hn0.ne' (Nat.dvd_of_mem_primeFactors hqS)
      exact dvd_trans (dvd_pow_self q hpos.ne') (dvd_prod_of_mem f hqT)
  have hbij : U = S.powerset.image (fun T => ∏ r ∈ T, f r) := by
    ext d
    simp only [U, mem_filter, mem_Icc, mem_image, mem_powerset]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd_dvd, hd_cop⟩
      have hd0 : d ≠ 0 := by omega
      have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hd_dvd) hd1
      have hpf_eq : S.filter (fun q => q ∣ d) = d.primeFactors := by
        ext q
        simp only [S, mem_filter, Nat.mem_primeFactors]
        exact ⟨fun ⟨⟨hp, _, _⟩, hqd⟩ => ⟨hp, hqd, hd0⟩,
          fun ⟨hp, hqd, _⟩ => ⟨⟨hp, hqd.trans hd_dvd, hn0.ne'⟩, hqd⟩⟩
      refine ⟨d.primeFactors, ?_, ?_⟩
      · rw [← hpf_eq]
        exact filter_subset _ _
      · calc
          ∏ q ∈ d.primeFactors, f q
              = ∏ q ∈ d.primeFactors, q ^ d.factorization q := by
                apply prod_congr rfl
                intro q hq
                have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
                have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
                have hqnd : ¬ q ∣ n / d := fun hdiv =>
                  hqp.ne_one (Nat.dvd_one.mp (hd_cop ▸ Nat.dvd_gcd hqd hdiv))
                have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
                have hfact := Nat.factorization_mul hd0 hq_pos.ne'
                have hzero : (n / d).factorization q = 0 :=
                  Finsupp.notMem_support_iff.mp (by
                    rw [Nat.support_factorization, Nat.mem_primeFactors]
                    rintro ⟨_, h, _⟩
                    exact hqnd h)
                have heq : n.factorization q = d.factorization q := by
                  rw [← hmul, hfact, Finsupp.add_apply, hzero, add_zero]
                dsimp only [f]
                rw [heq]
          _ = d := Nat.prod_factorization_pow_eq_self hd0
    · rintro ⟨T, hTS, rfl⟩
      have hmul : (∏ r ∈ T, f r) * (∏ r ∈ S \ T, f r) = n := by
        rw [mul_comm, Finset.prod_sdiff hTS, hprod_n]
      have hd_dvd : (∏ r ∈ T, f r) ∣ n := ⟨_, hmul.symm⟩
      have hd_pos : 0 < ∏ r ∈ T, f r := Nat.pos_of_dvd_of_pos hd_dvd hn0
      have hd_le : ∏ r ∈ T, f r ≤ n := Nat.le_of_dvd hn0 hd_dvd
      have hdiv_eq : n / (∏ r ∈ T, f r) = ∏ r ∈ S \ T, f r := by
        rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]
      refine ⟨⟨hd_pos, hd_le⟩, hd_dvd, ?_⟩
      rw [hdiv_eq]
      apply Nat.Coprime.prod_left
      intro q hqT
      apply Nat.Coprime.prod_right
      intro r hrST
      rw [mem_sdiff] at hrST
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hTS hqT)
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrST.1
      have hne : q ≠ r := fun h => hrST.2 (h ▸ hqT)
      exact ((hqp.coprime_iff_not_dvd).mpr fun h =>
        hne (hrp.eq_one_or_self_of_dvd q h |>.resolve_left hqp.ne_one)).pow _ _
  have hinj : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset,
      (∏ r ∈ T₁, f r) = (∏ r ∈ T₂, f r) → T₁ = T₂ := by
    intro T₁ h1 T₂ h2 heq
    rw [mem_powerset] at h1 h2
    ext q
    constructor
    · intro hq
      have hqS := h1 hq
      have hdvd := (hmem_dvd T₁ h1 q hqS).mpr hq
      rw [heq] at hdvd
      exact (hmem_dvd T₂ h2 q hqS).mp hdvd
    · intro hq
      have hqS := h2 hq
      have hdvd := (hmem_dvd T₂ h2 q hqS).mpr hq
      rw [← heq] at hdvd
      exact (hmem_dvd T₁ h1 q hqS).mp hdvd
  change (∑ d ∈ U, d) = ∏ q ∈ S, (f q + 1)
  rw [hbij, sum_image hinj]
  have hprod_add : (∏ q ∈ S, (f q + 1)) = ∑ T ∈ S.powerset, ∏ r ∈ T, f r := by
    have := Finset.prod_one_add (s := S) (f := f)
    simpa [add_comm] using this
  exact hprod_add.symm

theorem solution_H3 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H1_R1.H3 := by
  classical
  intro n hn
  have hn0 : 0 < n := hn.2
  let U := {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}
  have hU_eq : U = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [U, Erdos1052.properUnitaryDivisors, mem_insert, mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨hd1, hdn⟩, hd_dvd, hd_cop⟩
      rcases eq_or_lt_of_le hdn with rfl | hd_lt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd1, hd_lt⟩, hd_dvd, hd_cop⟩
    · rintro (rfl | ⟨⟨hd1, hd_lt⟩, hd_dvd, hd_cop⟩)
      · refine ⟨⟨hn0, le_rfl⟩, dvd_rfl, ?_⟩
        rw [Nat.div_self hn0]
        exact Nat.coprime_one_right _
      · exact ⟨⟨hd1, hd_lt.le⟩, hd_dvd, hd_cop⟩
  have hn_nmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have h2n : 2 * n = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    calc
      2 * n = n + ∑ i ∈ Erdos1052.properUnitaryDivisors n, i := by
        rw [hn.1, two_mul]
      _ = ∑ d ∈ U, d := by
        rw [hU_eq, sum_insert hn_nmem]
      _ = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
        unitary_divisor_sum_eq_prod hn0
      _ = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
        apply prod_congr rfl; intro p _; omega
  have hfact_2n : (2 * n).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by omega
    rw [h2n, Nat.factorization_prod hne, Finsupp.coe_finset_sum, Finset.sum_apply]
  have hlhs : n.factorization 2 ≤ (2 * n).factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hn0.ne', Finsupp.add_apply]
    omega
  have hno2 : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≠ 2),
      (1 + p ^ n.factorization p).factorization 2 = 0 := by
    apply sum_eq_zero
    intro p hp
    obtain ⟨hp_mem, hp2⟩ := mem_filter.mp hp
    have hp_eq : p = 2 := by omega
    subst hp_eq
    have hpos : 0 < n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0.ne'
        (Nat.dvd_of_mem_primeFactors hp_mem)
    have heven : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 hpos.ne'
    have hndvd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact Finsupp.notMem_support_iff.mp (by
      rw [Nat.support_factorization, Nat.mem_primeFactors]
      rintro ⟨_, h, _⟩
      exact hndvd h)
  have hrhs1 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    rw [← sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≠ 2), hno2, add_zero]
  have hrhs2 : ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 =
      (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p).factorization 2) +
      (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + p ^ n.factorization p).factorization 2) := by
    rw [← sum_filter_add_sum_filter_not (n.primeFactors.filter (fun p => p ≠ 2))
      (fun p => n.factorization p = 1)]
    congr 1
    · rw [filter_filter]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2.2, pow_one]
    · rw [filter_filter]
  omega

end OMA.Proof.Erdos1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H1_R1.H3 :=
  OMA.Proof.Erdos1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H1_R1_H3.solution_H3
