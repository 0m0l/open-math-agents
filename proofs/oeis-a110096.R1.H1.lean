import OMAReductions.R_oeis_a110096_R1

open OMA.S_oeis_a110096

theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n hn1 hn8
  have hex : ∃ k : ℕ, IsValid n k := by
    refine ⟨1605, by norm_num, ?_⟩
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h1 : 1 ≤ i := hi.1
    have h2 : i ≤ 8 := by omega
    interval_cases i <;> norm_num
  unfold a
  rw [dif_pos hex]
  classical
  exact (Nat.find_spec hex).1
