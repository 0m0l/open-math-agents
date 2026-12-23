import OMAStatements.S_arxiv_2610_31655

open OMA.S_arxiv_2610_31655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hE hEX hXX
  have key : ∀ j, j ≤ m → ∀ i, i < m →
      E i * numerator q X E j = (if i < j then q⁻¹ else q) • (numerator q X E j * E i) := by
    intro j
    induction j with
    | zero => intro _ i _; simp [numerator]
    | succ j ih =>
      intro hj i hi
      have ihi := ih (by omega) i hi
      simp only [numerator]
      rw [mul_sub, mul_smul_comm, ihi, ← mul_assoc]
      rcases lt_trichotomy i j with h | h | h
      · rw [hEX i j hi (by omega) (by omega), mul_assoc, hE i j h (by omega), if_pos h,
          if_pos (by omega)]
        simp only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_smul]
      · subst h
        rw [hXX i (by omega), if_neg (lt_irrefl _), if_pos (by omega)]
        simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, smul_sub, smul_smul]
        match_scalars <;> field_simp <;> ring_nf
      · have h2 : E i * E j = q • (E j * E i) := by
          rw [hE j i h hi, smul_smul, mul_inv_cancel₀ hq, one_smul]
        rw [hEX i j hi (by omega) (by omega), mul_assoc, h2, if_neg (by omega),
          if_neg (by omega)]
        simp only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_smul]
        match_scalars <;> ring
  intro i j hi hj
  rw [key (j+1) (by omega) i hi]
  congr 1
  split_ifs <;> first | rfl | omega
