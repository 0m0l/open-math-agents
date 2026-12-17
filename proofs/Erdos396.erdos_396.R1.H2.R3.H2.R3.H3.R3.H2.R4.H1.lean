import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4.H1 := by
  intro k B hk ho hB
  let P := (range (B + 1)).filter Nat.Prime
  let Q := ∏ q ∈ P, q
  let M := (k+1).factorial ^ 2 * Q
  have hQ : 0 < Q := Finset.prod_pos (fun q hq => (mem_filter.mp hq).2.pos)
  have hM : k + 1 < M := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ hQ)
    have h := Nat.self_le_factorial (k+1)
    rw [sq]
    nlinarith
  refine ⟨hM, dvd_mul_right _ _, ?_, ?_⟩
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact le_trans (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h1)) hB
    · have hq : Q ∣ B.factorial := by
        apply Finset.prod_primes_dvd
        · intro q hq
          exact (mem_filter.mp hq).2.prime
        · intro q hq
          exact (mem_filter.mp hq).2.dvd_factorial.mpr
            (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1))
      exact hp.dvd_factorial.mp (h2.trans hq)
  · intro t n
    have hmt := Nat.le_mul_of_pos_right M (show 0 < t+1 by omega)
    have hn : n + 1 = M * (t + 1) := by
      change M * (t+1) - 1 + 1 = M * (t+1)
      omega
    refine ⟨by omega, ?_⟩
    intro p hp hpk hpb i hi hpi
    have hpP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    have hpQ : p ∣ Q := dvd_prod_of_mem (fun q => q) hpP
    have hd : p ∣ n+1 := by
      rw [hn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpQ _) _
    have hj := Nat.dvd_sub hd hpi
    rw [show n+1-(n-i) = i+1 by omega] at hj
    have hp1 := Nat.le_of_dvd (Nat.succ_pos i) hj
    have he : p = k+1 := by omega
    obtain ⟨a,ha⟩ := ho
    have h2 : 2 ∣ p := ⟨a+1,by omega⟩
    have := (Nat.dvd_prime hp).mp h2
    omega
