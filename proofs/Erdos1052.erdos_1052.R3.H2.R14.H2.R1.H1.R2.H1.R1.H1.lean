import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H1_R1

/-!
# Unitary Divisor Sum Expansion over Squarefree Odd Support

For any unitary perfect number `n` whose odd prime factors all have multiplicity
at most `1` and with `m = padicValNat 2 n > 0`, splitting `n.primeFactors` at `2`
in both `∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 * n` and
`∏ p ∈ n.primeFactors, p ^ v_p(n) = n` gives
`(2 ^ m + 1) * ∏ p ∈ S, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ S, p` for
`S = n.primeFactors.erase 2`.
-/

-- Credit: @longvvy

open scoped BigOperators

private lemma usig_mul_of_coprime {x y : ℕ} (hxy : Nat.Coprime x y) :
    (∑ d ∈ (x * y).divisors, if Nat.Coprime d (x * y / d) then d else 0) =
      (∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0) *
        (∑ d ∈ y.divisors, if Nat.Coprime d (y / d) then d else 0) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (fun u hu v hv huv =>
    hxy.mul_injOn_divisors hu hv huv), Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hax := (Nat.mem_divisors.mp ha).1
  have hby := (Nat.mem_divisors.mp hb).1
  have e1 : Nat.Coprime a (y / b) :=
    (hxy.coprime_dvd_left hax).coprime_dvd_right (Nat.div_dvd_of_dvd hby)
  have e2 : Nat.Coprime b (x / a) :=
    (hxy.symm.coprime_dvd_left hby).coprime_dvd_right (Nat.div_dvd_of_dvd hax)
  have key : Nat.Coprime (a * b) (x * y / (a * b)) ↔
      Nat.Coprime a (x / a) ∧ Nat.Coprime b (y / b) := by
    rw [← Nat.div_mul_div_comm hax hby, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, e1⟩, ⟨e2, h.2⟩⟩⟩
  by_cases h1 : Nat.Coprime a (x / a) <;> by_cases h2 : Nat.Coprime b (y / b)
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

private lemma usig_one :
    (∑ d ∈ (1 : ℕ).divisors, if Nat.Coprime d (1 / d) then d else 0) = 1 := by
  simp

private lemma usig_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p ^ k).divisors, if Nat.Coprime d (p ^ k / d) then d else 0) = 1 + p ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ i ∈ Finset.range j,
      (if Nat.Coprime (p ^ (i + 1)) (p ^ (j + 1) / p ^ (i + 1)) then p ^ (i + 1) else 0) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, if_neg]
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega), Nat.coprime_self]
    exact hp.one_lt.ne'
  rw [Finset.sum_congr rfl hmid, Nat.div_self (pow_pos hp.pos _)]
  simp

private lemma usig_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  refine (Nat.multiplicative_factorization
    (fun m => ∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0)
    (fun x y hxy => usig_mul_of_coprime hxy) usig_one hn).trans ?_
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => usig_prime_pow (Nat.prime_of_mem_primeFactors hp) ?_
  exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)

private lemma balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hset : n.properDivisors.filter (fun d => Nat.Coprime d (n / d)) =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Erdos1052.properUnitaryDivisors,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, hlt⟩, hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩
    · rintro ⟨⟨-, hlt⟩, hd, hc⟩
      exact ⟨⟨hd, hlt⟩, hc⟩
  rw [← usig_eq_prod hpos.ne', ← Nat.insert_self_properDivisors hpos.ne',
    Finset.sum_insert Nat.self_notMem_properDivisors, ← Finset.sum_filter, hset, hs,
    Nat.div_self hpos, if_pos (Nat.coprime_one_right n)]
  ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H1_R1.H1 := by
  intro n hn hsq hm_pos
  set m := padicValNat 2 n
  set S := n.primeFactors.erase 2
  have hn0 : n ≠ 0 := hn.2.ne'
  have hm_eq : n.factorization 2 = m := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hm_eq]
    omega
  have hfac1 : ∀ p ∈ S, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have h1 : 1 ≤ n.factorization p :=
      (hpP.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpm)
    have hle1 : n.factorization p ≤ 1 := hsq p hpm hp2
    omega
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := balance_eq hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hlhs : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) = 2 * n := by
    calc (2 ^ m + 1) * ∏ p ∈ S, (p + 1)
        = (1 + 2 ^ n.factorization 2) * ∏ p ∈ S, (1 + p ^ n.factorization p) := by
          rw [hm_eq, add_comm 1 (2 ^ m)]
          congr 1
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [hfac1 p hp, pow_one, add_comm]
      _ = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
          rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
      _ = 2 * n := hbal
  have hrhs : 2 ^ (m + 1) * ∏ p ∈ S, p = 2 * n := by
    calc 2 ^ (m + 1) * ∏ p ∈ S, p
        = 2 * (2 ^ n.factorization 2 * ∏ p ∈ S, p ^ n.factorization p) := by
          rw [hm_eq, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [hfac1 p hp, pow_one]
      _ = 2 * (∏ p ∈ n.primeFactors, p ^ n.factorization p) := by
          rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem]
      _ = 2 * n := by rw [hprod]
  exact hlhs.trans hrhs.symm
