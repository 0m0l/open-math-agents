import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3.H3 := by
  intro n hn p k hp hnk
  obtain ⟨hsum, -⟩ := hn
  subst hnk
  have hsub : Erdos1052.properUnitaryDivisors (p ^ k) ⊆ {1} := by
    intro d hd
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd
    obtain ⟨⟨_, hlt⟩, hdvd, hcop⟩ := hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rw [Finset.mem_singleton]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exfalso
      have hjk : j < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
      rw [Nat.pow_div hj hp.pos] at hcop
      have hg : p ∣ Nat.gcd (p ^ j) (p ^ (k - j)) :=
        Nat.dvd_gcd (dvd_pow_self p hj0.ne') (dvd_pow_self p (by omega))
      rw [Nat.Coprime.gcd_eq_one hcop] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  have hle : ∑ i ∈ Erdos1052.properUnitaryDivisors (p ^ k), i ≤ 1 :=
    calc _ ≤ ∑ i ∈ ({1} : Finset ℕ), i := Finset.sum_le_sum_of_subset hsub
      _ = 1 := by simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Erdos1052.properUnitaryDivisors] at hsum
  · have h1 : p ≤ p ^ k := Nat.le_self_pow hk.ne' p
    have h2 := hp.two_le
    omega
