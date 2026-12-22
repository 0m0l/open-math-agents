import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1

-- Shorter proof (the first solve keeps its credit): d divides 2e but not e, so only the prime 2 can break d | e.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro d e hd h1 h2
  have he : e ≠ 0 := by rintro rfl; simp at h2
  have h := (Nat.factorization_le_iff_dvd hd (by omega)).2 h1
  obtain ⟨p, hp⟩ := not_forall.1 (mt (Nat.factorization_le_iff_dvd hd he).1 h2)
  rw [Nat.factorization_mul two_ne_zero he, Nat.prime_two.factorization] at h
  have a := h p
  have b := h 2
  simp [Finsupp.single_apply] at a b hp
  split_ifs at a with q
  · subst q
    rw [← Nat.factorization_def d Nat.prime_two, ← Nat.factorization_def e Nat.prime_two]
    exact ⟨Nat.dvd_of_factorization_pos (by omega), by omega⟩
  · omega
