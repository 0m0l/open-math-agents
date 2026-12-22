import OMAReductions.R_oeis_a291545_R1

open OMA.S_oeis_a291545

theorem OMA.solution : OMA.R_oeis_a291545_R1.H2 := by
  intro n hn m hm
  rcases hm with ⟨hnm, hdvd⟩
  set j : ℕ := (n + 1) / 2
  have hj_pos : 0 < j := by omega
  have hj_le_n : j ≤ n := by omega
  have hmj_ge : 2 ≤ m - j := by omega
  have hno_prime : ∀ q : ℕ, m - j < q → q ≤ m → ¬ q.Prime := by
    intro q hq1 hq2 hqp
    have hq_mem : q ∈ Finset.Icc (m - n + 1) m := Finset.mem_Icc.mpr ⟨by omega, hq2⟩
    have hq_dvd_lhs : q ∣ ∏ i ∈ Finset.Icc (m - n + 1) m, i :=
      Finset.dvd_prod_of_mem _ hq_mem
    have hq_dvd_rhs : q ∣ ∏ i ∈ Finset.Icc (m + 1) (2 * m - n), i :=
      hq_dvd_lhs.trans hdvd
    obtain ⟨i, hi_mem, hqi⟩ :=
      (Prime.dvd_finsetProd_iff (Nat.Prime.prime hqp) id).mp hq_dvd_rhs
    rw [Finset.mem_Icc] at hi_mem
    obtain ⟨t, ht⟩ := hqi
    have ht_ge : 2 ≤ t := by
      rcases t with _ | _ | t
      · simp at ht; omega
      · simp at ht; omega
      · omega
    have h2q_le : 2 * q ≤ i := by
      calc 2 * q ≤ q * t := by nlinarith
        _ = i := ht.symm
    omega
  let S : Finset ℕ := (Finset.Icc 2 (m - j)).filter Nat.Prime
  have hS_nonempty : S.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hmj_ge⟩, Nat.prime_two⟩⟩
  set p : ℕ := S.max' hS_nonempty
  have hp_mem : p ∈ S := Finset.max'_mem S hS_nonempty
  have hp_icc : p ∈ Finset.Icc 2 (m - j) := (Finset.mem_filter.mp hp_mem).1
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
  have hp_ge : 2 ≤ p := (Finset.mem_Icc.mp hp_icc).1
  have hp_le : p ≤ m - j := (Finset.mem_Icc.mp hp_icc).2
  have hp_add_j : p + j ≤ m := (Nat.le_sub_iff_add_le (by omega)).mp hp_le
  have hp_nonprime : ∀ i ∈ Finset.Icc 1 j, ¬ (p + i).Prime := by
    intro i hi hpi
    rw [Finset.mem_Icc] at hi
    by_cases h_le : p + i ≤ m - j
    · have hmem : p + i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h_le⟩, hpi⟩
      have hle_p : p + i ≤ p := Finset.le_max' S (p + i) hmem
      omega
    · have h_gt : m - j < p + i := Nat.lt_of_not_le h_le
      exact hno_prime (p + i) h_gt (by omega) hpi
  have hA_le : A104138 j ≤ p := Nat.sInf_le ⟨hp_prime, hp_nonprime⟩
  omega
