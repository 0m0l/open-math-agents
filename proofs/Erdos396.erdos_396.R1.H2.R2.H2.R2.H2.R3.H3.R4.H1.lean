import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4

open Finset

private lemma prod_range_succ_eq_factorial (m : ℕ) :
    ∏ i ∈ Finset.range m, (i + 1) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4.H1 := by
  intro k n hkn hfac
  refine ⟨fun p => 2 * (Nat.factorial (k + 1)).factorization p, ?_⟩
  intro p hp hpk
  set v := (Nat.factorial (k + 1)).factorization p with hv_def
  have hp2v : p ^ (2 * v) ∣ n + 1 := by
    have h1 : p ^ v ∣ (k + 1).factorial := Nat.ordProj_dvd (k + 1).factorial p
    have h2 : (p ^ v) ^ 2 ∣ (k + 1).factorial ^ 2 := pow_dvd_pow_of_dvd h1 2
    rw [← pow_mul, mul_comm] at h2
    exact h2.trans hfac
  refine ⟨hp2v, ?_⟩
  have hfac_ne : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero (k + 1)
  have hchoose_ne : n.choose (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  have hv_pos : 1 ≤ v := by
    have hpdvd : p ∣ (k + 1).factorial := hp.dvd_factorial.mpr hpk
    have : p ^ 1 ∣ (k + 1).factorial := by simpa using hpdvd
    exact (hp.pow_dvd_iff_le_factorization hfac_ne).mp this
  have hdesc : (k + 1).factorial.factorization p + (n.choose (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    have h1 : ((k + 1).factorial * n.choose (k + 1)).factorization p =
        (k + 1).factorial.factorization p + (n.choose (k + 1)).factorization p := by
      rw [Nat.factorization_mul hfac_ne hchoose_ne, Finsupp.add_apply]
    rw [← h1, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega)]
    simp [Finsupp.finset_sum_apply]
  have hterm : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ (i + 1).factorization p := by
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.mp hi
    have hi_le_v : (i + 1).factorization p ≤ v := by
      have hd : i + 1 ∣ (k + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      exact (Nat.factorization_le_iff_dvd (by omega) hfac_ne).mpr hd p
    set m := min ((n - i).factorization p) (2 * v)
    have hm1 : p ^ m ∣ n - i :=
      (pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd (n - i) p)
    have hm2 : p ^ m ∣ n + 1 :=
      (pow_dvd_pow p (min_le_right _ _)).trans hp2v
    have hm3 : p ^ m ∣ i + 1 := by
      have hsub := Nat.dvd_sub hm2 hm1
      have heq : n + 1 - (n - i) = i + 1 := by omega
      rwa [heq] at hsub
    have hm_le : m ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hm3
    omega
  have hsum_fac : ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p = v := by
    rw [hv_def, ← prod_range_succ_eq_factorial (k + 1),
      Nat.factorization_prod (fun i _ => by omega)]
    simp [Finsupp.finset_sum_apply]
  calc
    (k + 1).factorial.factorization p + (n.choose (k + 1)).factorization p
        = ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := hdesc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p := Finset.sum_le_sum hterm
    _ = v := hsum_fac
    _ ≤ 2 * v := by omega
