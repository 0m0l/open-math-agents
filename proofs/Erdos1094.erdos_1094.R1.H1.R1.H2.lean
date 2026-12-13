import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H2 := by
  intro n k hk hnk hmin
  have hquot : 0 < n / k := Nat.div_pos (by omega) hk
  have hrem : n % k < k := Nat.mod_lt n hk
  have hsplit := Nat.mod_add_div n k
  have hm : n - n % k = k * (n / k) := by omega
  have hdiv : k * (n / k) ∣ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range, ← hm]
    exact Finset.dvd_prod_of_mem (fun i => n - i) (Finset.mem_range.mpr hrem)
  have hcopK : (n.choose k).Coprime k :=
    Nat.coprime_of_lt_minFac hk.ne' ((le_max_right _ _).trans_lt hmin)
  have hcopQ : (n.choose k).Coprime (n / k) :=
    Nat.coprime_of_lt_minFac hquot.ne' ((le_max_left _ _).trans_lt hmin)
  have hfac : k * (n / k) ≤ k.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos k) ((hcopK.mul_right hcopQ).symm.dvd_of_dvd_mul_right hdiv)
  omega
