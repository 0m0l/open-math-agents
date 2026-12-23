import OMAReductions.R_Erdos396_erdos_396_R28_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R28_H2_R1.H2 := by
  intro m n p hm hn _hp hmp
  have separate : ∀ a b : ℕ, a < b → b < m → p ∣ n - a → p ∣ n - b → False := by
    intro a b hab hb ha' hb'
    have hd := Nat.dvd_sub ha' hb'
    rw [show n - a - (n - b) = b - a by omega] at hd
    have := Nat.le_of_dvd (by omega : 0 < b - a) hd
    omega
  obtain ⟨i, hi, unique⟩ : ∃ i < m, ∀ j < m, p ∣ n - j → j = i := by
    by_cases hit : ∃ i < m, p ∣ n - i
    · obtain ⟨i, hi, hdi⟩ := hit
      refine ⟨i, hi, ?_⟩
      intro j hj hdj
      rcases lt_trichotomy j i with h | h | h
      · exact (separate j i h hi hdj hdi).elim
      · exact h
      · exact (separate i j h hj hdi hdj).elim
    · exact ⟨0, hm, fun j hj hdj => (hit ⟨j, hj, hdj⟩).elim⟩
  refine ⟨i, hi, ?_⟩
  have nz : ∀ j ∈ range m, n - j ≠ 0 := by
    intro j hj
    have := mem_range.mp hj
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply nz]
  apply sum_eq_single_of_mem i (mem_range.mpr hi)
  intro j hj hne
  exact Nat.factorization_eq_zero_of_not_dvd fun hd => hne (unique j (mem_range.mp hj) hd)
