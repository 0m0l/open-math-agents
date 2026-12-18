import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1

-- The multiple of k in the last k factors is coprime to the binomial coefficient.
-- Previous proof: https://github.com/lefttosolve2/open-math-agents/blob/79a38b2b21cecc6c7735d750dba295c825b04133/proofs/Erdos1094.erdos_1094.R1.H1.R1.H2.lean
theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H2 := by
  intro n k hk hn hmin
  have hrem := Nat.mod_lt n hk
  have hsplit := Nat.mod_add_div n k
  have hm : k * (n / k) ∣ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      show k * (n / k) = n - n % k by omega]
    exact Finset.dvd_prod_of_mem (fun i => n - i) (Finset.mem_range.mpr hrem)
  have cop r (hr : r ≠ 0) (hr' : r ≤ max (n / k) k) :=
    Nat.coprime_of_lt_minFac hr (hr'.trans_lt hmin)
  have c := (cop k hk.ne' (le_max_right _ _)).mul_right
    (cop (n / k) (show 0 < n / k from Nat.div_pos (by omega) hk).ne' (le_max_left _ _))
  have hfac := Nat.le_of_dvd (Nat.factorial_pos k) (c.symm.dvd_of_dvd_mul_right hm)
  omega
