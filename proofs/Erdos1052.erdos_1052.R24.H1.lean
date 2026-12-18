import OMAReductions.R_Erdos1052_erdos_1052_R24

open Finset
open scoped BigOperators

private lemma mod3_pow_eq (q e : ℕ) :
    (q % 3 = 2 ∧ Odd e → (1 + q ^ e) % 3 = 0) ∧
    (1 ≤ e → ¬ (q % 3 = 2 ∧ Odd e) → (1 + q ^ e) % 3 ≠ 0) := by
  have hpow2 : ∀ k : ℕ, (2 ^ (2 * k)) % 3 = 1 ∧ (2 ^ (2 * k + 1)) % 3 = 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      constructor
      · have h1 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by ring
        rw [h1, Nat.mul_mod, ih.1]
      · have h1 : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
        rw [h1, Nat.mul_mod, ih.2]
  constructor
  · rintro ⟨hq, k, rfl⟩
    rw [Nat.add_mod, Nat.pow_mod, hq, (hpow2 k).2]
  · intro he hnot
    have hqmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hqmod with h0 | h1 | h2
    · rw [Nat.add_mod, Nat.pow_mod, h0, zero_pow (by omega : e ≠ 0)]
      omega
    · rw [Nat.add_mod, Nat.pow_mod, h1, one_pow]
      omega
    · have heven : Even e := Nat.not_odd_iff_even.mp (fun hodd => hnot ⟨h2, hodd⟩)
      obtain ⟨k, hk⟩ := heven
      have he2 : e = 2 * k := by omega
      rw [he2, Nat.add_mod, Nat.pow_mod, h2, (hpow2 k).1]
      omega

private lemma fact3_one_add_prime_pow (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) :
    ((q % 3 = 2 ∧ Odd e) → 1 ≤ (1 + q ^ e).factorization 3) ∧
    (¬ (q % 3 = 2 ∧ Odd e) → (1 + q ^ e).factorization 3 = 0) := by
  have hne0 : 1 + q ^ e ≠ 0 := by omega
  constructor
  · intro hcond
    have hdvd : 3 ∣ 1 + q ^ e := Nat.dvd_of_mod_eq_zero ((mod3_pow_eq q e).1 hcond)
    have hpos : 0 < (1 + q ^ e).factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three hne0 hdvd
    omega
  · intro hnot
    have hndvd : ¬ 3 ∣ 1 + q ^ e := by
      intro hdvd
      exact (mod3_pow_eq q e).2 he hnot (Nat.mod_eq_zero_of_dvd hdvd)
    exact Nat.factorization_eq_zero_of_not_dvd hndvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R24.H1 := by
  refine ⟨fact3_one_add_prime_pow, ?_⟩
  intro n hn hprod
  let D₃ := n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))
  have hfact_prod : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization 3 =
      ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 := by
    rw [Nat.factorization_prod (fun q _ => by positivity), Finsupp.finset_sum_apply]
  have hfact_rhs : (2 * n).factorization 3 = n.factorization 3 := by
    rw [Nat.factorization_mul (by omega) hn.ne', Finsupp.add_apply]
    have h2 : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have hsum_eq : n.factorization 3 = ∑ q ∈ D₃, (1 + q ^ n.factorization q).factorization 3 := by
    rw [← hfact_rhs, ← hprod, hfact_prod]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun q hq hnotD => ?_)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_pos : 1 ≤ n.factorization q := by
      have hpos := Nat.Prime.factorization_pos_of_dvd hq_prime hn.ne' (Nat.dvd_of_mem_primeFactors hq)
      omega
    have hnot : ¬ (q % 3 = 2 ∧ Odd (n.factorization q)) := by
      intro hc
      exact hnotD (Finset.mem_filter.mpr ⟨hq, hc⟩)
    exact (fact3_one_add_prime_pow q (n.factorization q) hq_prime hq_pos).2 hnot
  have hcard_le : D₃.card ≤ n.factorization 3 := by
    rw [hsum_eq]
    calc D₃.card = ∑ _q ∈ D₃, 1 := by simp
      _ ≤ ∑ q ∈ D₃, (1 + q ^ n.factorization q).factorization 3 := by
        apply Finset.sum_le_sum
        intro q hq
        have hmem := Finset.mem_filter.mp hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hmem.1
        have hq_pos : 1 ≤ n.factorization q := by
          have hpos := Nat.Prime.factorization_pos_of_dvd hq_prime hn.ne'
            (Nat.dvd_of_mem_primeFactors hmem.1)
          omega
        exact (fact3_one_add_prime_pow q (n.factorization q) hq_prime hq_pos).1 hmem.2
  refine ⟨hsum_eq, hcard_le, ?_⟩
  constructor
  · intro hndvd
    have h0 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    have hcard0 : D₃.card = 0 := by omega
    exact Finset.card_eq_zero.mp hcard0
  · intro hempty hdvd
    have hpos : 0 < n.factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn.ne' hdvd
    have hD3 : D₃ = ∅ := hempty
    rw [hsum_eq, hD3, Finset.sum_empty] at hpos
    omega
