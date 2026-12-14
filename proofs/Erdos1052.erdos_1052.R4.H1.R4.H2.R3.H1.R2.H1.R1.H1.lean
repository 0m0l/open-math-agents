import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
Proof of `Erdos1052.erdos_1052.R4.H1.R4.H2.R3.H1.R2.H1.R1.H1`:
for any Mersenne prime `q ≠ 3` and `q ∣ 1 + r ^ e`, we have `r ≠ 2` and `Odd e`.
-/

private lemma eq_pow_two_of_primeFactors_subset {n : ℕ} (hn : n ≠ 0)
    (hpf : n.primeFactors ⊆ {2}) : ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨n.factorization 2, ?_⟩
  have hprod := Nat.prod_primeFactors_pow_factorization hn
  by_cases h2 : 2 ∈ n.primeFactors
  · have hset : n.primeFactors = {2} := by
      ext p
      constructor
      · intro hp
        exact hpf hp
      · intro hp
        rw [Finset.mem_singleton.mp hp]
        exact h2
    rw [hset, Finset.prod_singleton] at hprod
    exact hprod
  · have hset : n.primeFactors = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      exact h2 (Finset.mem_singleton.mp (hpf hp) ▸ hp)
    rw [hset, Finset.prod_empty] at hprod
    have hfac : n.factorization 2 = 0 := by
      rw [hprod]
      simp
    rw [hfac, pow_zero]
    exact hprod

private lemma mersenne_exp_ge_three_and_odd {q k : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hk : q + 1 = 2 ^ k) : 3 ≤ k ∧ Odd k := by
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hle : k ≤ 2 := by omega
    have hq2 : 2 ≤ q := hq.two_le
    interval_cases k <;> omega
  refine ⟨hk3, ?_⟩
  by_contra hnotodd
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnotodd
  have hm2 : 2 ≤ m := by omega
  have hpow : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
  have hfac : (2 ^ m - 1) * (2 ^ m + 1) = q := by
    have hsq : 2 ^ k = 2 ^ m * 2 ^ m := by
      rw [hm, pow_add]
    zify [show 1 ≤ 2 ^ m by omega, show 1 ≤ 2 ^ k by omega]
    have h1 : (q : ℤ) + 1 = (2 ^ k : ℕ) := by exact_mod_cast hk
    have h2 : ((2 ^ k : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) * ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast hsq
    linarith
  have hdvd : 2 ^ m - 1 ∣ q := ⟨2 ^ m + 1, hfac.symm⟩
  rcases hq.eq_one_or_self_of_dvd (2 ^ m - 1) hdvd with h1 | hself
  · omega
  · have hpos : 1 ≤ 2 ^ m - 1 := by omega
    have hgt : 2 ≤ 2 ^ m + 1 := by omega
    have hlt : 2 ^ m - 1 < (2 ^ m - 1) * (2 ^ m + 1) := by nlinarith
    omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2_H1_R1.H1 := by
  intro q r e hq hq3 hpf hdvd
  obtain ⟨k, hk⟩ := eq_pow_two_of_primeFactors_subset (show q + 1 ≠ 0 by omega) hpf
  obtain ⟨hk3, hkodd⟩ := mersenne_exp_ge_three_and_odd hq hq3 hk
  have : Fact q.Prime := ⟨hq⟩
  have hmod4 : q % 4 = 3 := by
    have h4dvd : 4 ∣ q + 1 := by
      rw [hk]
      exact pow_dvd_pow 2 (by omega : 2 ≤ k)
    obtain ⟨t, ht⟩ := h4dvd
    omega
  have hno : ¬ IsSquare (-1 : ZMod q) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hmod4
  have hre : (r : ZMod q) ^ e = -1 := by
    have h0 : ((1 + r ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_right h0
  constructor
  · intro hr2
    subst hr2
    obtain ⟨m, hm⟩ := hkodd
    have h2k : (2 : ZMod q) ^ k = 1 := by
      have hcast : ((q + 1 : ℕ) : ZMod q) = ((2 ^ k : ℕ) : ZMod q) := congrArg Nat.cast hk
      push_cast at hcast
      simp only [ZMod.natCast_self, zero_add] at hcast
      exact hcast.symm
    have hsq2 : ((2 : ZMod q) ^ (m + 1)) ^ 2 = 2 := by
      calc ((2 : ZMod q) ^ (m + 1)) ^ 2
          = (2 : ZMod q) ^ (2 * m + 1) * 2 := by ring
        _ = (2 : ZMod q) ^ k * 2 := by rw [← hm]
        _ = 1 * 2 := by rw [h2k]
        _ = 2 := one_mul 2
    refine hno ⟨((2 : ZMod q) ^ (m + 1)) ^ e, ?_⟩
    rw [← sq]
    calc (-1 : ZMod q)
        = (2 : ZMod q) ^ e := hre.symm
      _ = (((2 : ZMod q) ^ (m + 1)) ^ 2) ^ e := by rw [hsq2]
      _ = (((2 : ZMod q) ^ (m + 1)) ^ e) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  · by_contra hnotodd
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnotodd
    refine hno ⟨(r : ZMod q) ^ t, ?_⟩
    rw [← sq]
    calc (-1 : ZMod q)
        = (r : ZMod q) ^ e := hre.symm
      _ = (r : ZMod q) ^ (t + t) := by rw [ht]
      _ = ((r : ZMod q) ^ t) ^ 2 := by rw [pow_add, sq]
