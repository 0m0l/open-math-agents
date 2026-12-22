import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
/- References:
Erdős 396 contributors, factorial_square_stability and window_factorization (2026).
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R1.lean
E. E. Kummer, Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen (1852).
https://doi.org/10.1515/crll.1852.44.93
-/

open Finset

private lemma offset_valuation :
  ∀ B n i p : ℕ, p.Prime → p ≤ B → i + 1 ≤ B → i < n →
    B.factorial ^ 2 ∣ n + 1 → (n - i).factorization p = (i + 1).factorization p := by
  intro B n i p hp hpB hiB hin hm
  have hi : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have hn : n - i ≠ 0 := by omega
  let a := (i + 1).factorization p
  have ha : p ^ a ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hi).2 le_rfl
  have ha' : p ^ (a + 1) ∣ n + 1 := by
    apply dvd_trans _ hm
    rw [pow_succ, pow_two]
    exact Nat.mul_dvd_mul (ha.trans (Nat.dvd_factorial (Nat.succ_pos i) hiB))
      (Nat.dvd_factorial hp.pos hpB)
  have hb : p ^ a ∣ n - i := by
    have hprev : p ^ a ∣ p ^ (a + 1) := by rw [pow_succ]; exact dvd_mul_right _ _
    simpa only [show n + 1 - (i + 1) = n - i by omega] using
      Nat.dvd_sub (hprev.trans ha') ha
  apply le_antisymm
  · by_contra h
    have hpow := (hp.pow_dvd_iff_le_factorization hn).2 (show a + 1 ≤ _ by omega)
    have hsub := Nat.dvd_sub ha' hpow
    rw [show n + 1 - (n - i) = i + 1 by omega] at hsub
    have := (hp.pow_dvd_iff_le_factorization hi).1 hsub
    omega
  · exact (hp.pow_dvd_iff_le_factorization hn).1 hb

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hm
  have hwindow : (n.descFactorial (k + 1)).factorization p = (k + 1).factorial.factorization p := by
    calc
      _ = ∑ i ∈ range (k + 1), (n - i).factorization p := by
        rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply]
        intro i hi
        have := mem_range.mp hi
        omega
      _ = ∑ i ∈ range (k + 1), (i + 1).factorization p := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        exact offset_valuation (k + 1) n i p hp hpk (by omega) (by omega) hm
      _ = _ := by
        rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply]
        intro i _
        exact Nat.succ_ne_zero i
  have hd : (k + 1).factorial ∣ n.centralBinom :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hm.trans (Nat.succ_dvd_centralBinom n))
  rw [hwindow]
  apply le_trans ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.centralBinom_pos _).ne').2 hd p)
  apply le_of_eq
  rw [Nat.centralBinom_eq_two_mul_choose]
  simpa only [show 2 * n - n = n by omega, ← two_mul] using
    (Nat.factorization_choose hp (show n ≤ 2 * n by omega)
      (Nat.lt_succ_of_le (Nat.log_le_self p (2 * n))))
