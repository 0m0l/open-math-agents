import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H1 := by
  intro c a S hc ha
  dsimp only
  intro hS hbal
  have hc0 : c ≠ 0 := by rcases hc with ⟨k, rfl⟩; omega
  have h2nc : ¬ 2 ∣ c := by rcases hc with ⟨k, rfl⟩; omega
  have h2pow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hcop2c : Nat.Coprime (2 ^ a) c :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2nc).pow_left a
  have hpf_b : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2pow0 hc0, Nat.primeFactors_pow 2 (by omega),
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have h2notc : 2 ∉ c.primeFactors := by
    intro hm
    exact h2nc (Nat.dvd_of_mem_primeFactors hm)
  have hfac2_b : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2nc, add_zero]
  have hfacq_b : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2notc (h ▸ hq)
    rw [Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_apply, if_neg (Ne.symm hq2), zero_add]
  have hu_eq : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf_b, Finset.prod_insert h2notc, hfac2_b]
    congr 1
    exact Finset.prod_congr rfl (fun q hq => by rw [hfacq_b q hq])
  have hprodS0 : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hprod1S0 : ∏ p ∈ S, (1 + p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hprodc0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have h12a0 : 1 + 2 ^ a ≠ 0 := by positivity
  have hu0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 := by
    rw [hu_eq]; exact mul_ne_zero h12a0 hprodc0
  have hval := congrArg (fun m : ℕ => m.factorization 2) hbal
  rw [Nat.factorization_mul hu0 hprod1S0, Finsupp.add_apply, hu_eq,
    Nat.factorization_mul h12a0 hprodc0, Finsupp.add_apply,
    Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply] at hval
  have hv12a : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_left hpow).mp hd
    omega
  rw [hv12a, zero_add] at hval
  have h2b0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero h2pow0 hc0)
  rw [Nat.factorization_mul h2b0 hprodS0, Finsupp.add_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero h2pow0 hc0), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, hfac2_b,
    Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply] at hval
  have hvS2 : ∑ p ∈ S, p.factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp2 : p ≠ 2 := by
      intro h2eq
      subst h2eq
      exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    rw [(hS p hp).1.factorization, Finsupp.single_apply, if_neg hp2]
  rw [hvS2, add_zero, Nat.add_comm 1 a] at hval
  have hcard_le : S.card + (S.filter (fun p => p % 4 = 3)).card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    have hsum1 : S.card + (S.filter (fun p => p % 4 = 3)).card =
        ∑ p ∈ S, (1 + if p % 4 = 3 then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
    rw [hsum1]
    apply Finset.sum_le_sum
    intro p hp
    have hp_prime := (hS p hp).1
    have hp2 : p ≠ 2 := by
      intro h2eq
      subst h2eq
      exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    have h2dvd : 2 ∣ 1 + p := by
      obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two hp2
      exact ⟨k + 1, by omega⟩
    have hv1 : 1 ≤ (1 + p).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by positivity) h2dvd
    split_ifs with h4
    · have h4dvd : 2 ^ 2 ∣ 1 + p := ⟨(1 + p) / 4, by omega⟩
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
    · omega
  have h5le : 5 * (S.filter (fun q => 32 ∣ 1 + q)).card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc 5 * (S.filter (fun q => 32 ∣ 1 + q)).card
        = ∑ _q ∈ S.filter (fun q => 32 ∣ 1 + q), 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ S.filter (fun q => 32 ∣ 1 + q), (1 + q).factorization 2 := by
          apply Finset.sum_le_sum
          intro q hq
          have h32 : 2 ^ 5 ∣ 1 + q := (Finset.mem_filter.mp hq).2
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h32
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact ⟨hval, by omega⟩
