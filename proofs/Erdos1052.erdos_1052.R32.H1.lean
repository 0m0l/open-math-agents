import OMAReductions.R_Erdos1052_erdos_1052_R32

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R32.H1 := by
  intro n hn ha hfac hprod r hr hr8
  have hn0 : n ≠ 0 := hn.ne'
  have hr2 : r ≠ 2 := by omega
  have hr4 : r % 4 = 3 := by omega
  haveI : Fact r.Prime := ⟨hr⟩
  have hneg1_nsq : ¬ ∃ y : ZMod r, y ^ 2 = -1 := by
    rintro ⟨y, hy⟩
    have hsq : IsSquare (-1 : ZMod r) := ⟨y, by rw [← sq, hy]⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hr4
  have h2sq : IsSquare (2 : ZMod r) :=
    (ZMod.exists_sq_eq_two_iff hr2).mpr (Or.inr hr8)
  have hnotr_2 : ¬ r ∣ 1 + 2 ^ n.factorization 2 := by
    intro hrd
    have hz : ((1 + 2 ^ n.factorization 2 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + 2 ^ n.factorization 2) r).mpr hrd
    push_cast at hz
    obtain ⟨t, ht⟩ := h2sq
    apply hneg1_nsq
    refine ⟨t ^ n.factorization 2, ?_⟩
    have hpow : (t ^ n.factorization 2) ^ 2 = (2 : ZMod r) ^ n.factorization 2 := by
      rw [← pow_mul, mul_comm, pow_mul, sq, ← ht]
    rw [hpow]
    linear_combination hz
  have hvr : n.factorization r =
      ∑ p ∈ (n.primeFactors.erase 2).erase r, (1 + p ^ n.factorization p).factorization r := by
    have hprod_ne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
    have h2n_vr : (2 * n).factorization r = n.factorization r := by
      rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply]
      have h2r : (2 : ℕ).factorization r = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdiv
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)
      omega
    have hall : n.factorization r =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
      rw [← h2n_vr, ← hprod, Nat.factorization_prod hprod_ne, Finsupp.finset_sum_apply]
    rw [hall]
    have hzero2 : (1 + 2 ^ n.factorization 2).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnotr_2
    have hzeror : (1 + r ^ n.factorization r).factorization r = 0 := by
      by_cases hrm : r ∈ n.primeFactors
      · have hrpos : 1 ≤ n.factorization r :=
          Nat.Prime.factorization_pos_of_dvd hr hn0 (Nat.dvd_of_mem_primeFactors hrm)
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdiv
        exact hr.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self r (by omega))).mp hdiv)
      · apply Nat.factorization_eq_zero_of_not_dvd
        have hv0 : n.factorization r = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hd => hrm (Nat.mem_primeFactors.mpr ⟨hr, hd, hn0⟩))
        rw [hv0, pow_zero]
        intro hdiv
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)
    have hs1 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization r := by
      by_cases h2m : 2 ∈ n.primeFactors
      · rw [← Finset.add_sum_erase _ _ h2m, hzero2, zero_add]
      · rw [Finset.erase_eq_of_notMem h2m]
    have hs2 : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization r =
        ∑ p ∈ (n.primeFactors.erase 2).erase r, (1 + p ^ n.factorization p).factorization r := by
      by_cases hrm : r ∈ n.primeFactors.erase 2
      · rw [← Finset.add_sum_erase _ _ hrm, hzeror, zero_add]
      · rw [Finset.erase_eq_of_notMem hrm]
    rw [hs1, hs2]
  have hcond : ∀ p ∈ (n.primeFactors.erase 2).erase r,
      r ∣ 1 + p ^ n.factorization p →
      ¬ IsSquare (p : ZMod r) ∧ Odd (n.factorization p) := by
    intro p _ hrd
    have hz : ((1 + p ^ n.factorization p : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + p ^ n.factorization p) r).mpr hrd
    push_cast at hz
    constructor
    · rintro ⟨t, ht⟩
      apply hneg1_nsq
      refine ⟨t ^ n.factorization p, ?_⟩
      have hpow : (t ^ n.factorization p) ^ 2 = (p : ZMod r) ^ n.factorization p := by
        rw [← pow_mul, mul_comm, pow_mul, sq, ← ht]
      rw [hpow]
      linear_combination hz
    · by_contra hne
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hne
      have he2 : n.factorization p = 2 * k := by omega
      apply hneg1_nsq
      refine ⟨(p : ZMod r) ^ k, ?_⟩
      have hpow : ((p : ZMod r) ^ k) ^ 2 = (p : ZMod r) ^ n.factorization p := by
        rw [he2, ← pow_mul, mul_comm]
      rw [hpow]
      linear_combination hz
  refine ⟨hnotr_2, hvr, hcond, fun hrn => ?_⟩
  have hvpos : 0 < n.factorization r :=
    Nat.Prime.factorization_pos_of_dvd hr hn0 hrn
  rw [hvr] at hvpos
  obtain ⟨q, hqmem, hqpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvpos.ne'
  have hqr : r ∣ 1 + q ^ n.factorization q :=
    Nat.dvd_of_factorization_pos hqpos
  obtain ⟨hqnsq, hqodd⟩ := hcond q hqmem hqr
  exact ⟨q, hqmem, hqnsq, hqodd, hqr⟩
