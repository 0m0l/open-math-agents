import OMAReductions.R_Erdos950_erdos_950_parts_ii_R1_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos950_erdos_950_parts_ii_R1_H2_R1.H1 := by
  intro hcore M N
  obtain ⟨n, hn, hbound⟩ := hcore M N
  refine ⟨n, hn, ?_⟩
  set S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d))
  set P : ℕ := ∏ d ∈ S, d
  have hP_pos : 0 < P := Finset.prod_pos fun d hd => by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    omega
  have hP_posQ : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
  have hmul : (P : ℚ) * (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) =
      ((∑ d ∈ S, P / d : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      omega
    have hd_dvd : d ∣ P := Finset.dvd_prod_of_mem _ hd
    have hd_posQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    have hdiv : ((P / d : ℕ) : ℚ) * (d : ℚ) = (P : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hd_dvd
    rw [mul_one_div, div_eq_iff hd_posQ.ne', hdiv]
  have hboundQ : (M : ℚ) * (P : ℚ) ≤ ((∑ d ∈ S, P / d : ℕ) : ℚ) := by
    exact_mod_cast hbound
  rw [← hmul] at hboundQ
  exact le_of_mul_le_mul_left (by linarith) hP_posQ
