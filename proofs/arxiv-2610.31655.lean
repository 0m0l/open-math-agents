import OMAStatements.S_arxiv_2610_31655

open OMA.S_arxiv_2610_31655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hEE hEX hjj
  have P : ∀ j, j ≤ m → ∀ i, i < m →
      E i * numerator q X E j = (if i < j then q⁻¹ else q) • (numerator q X E j * E i) := by
    intro j
    induction j with
    | zero => intro _ i _; simp [numerator]
    | succ j ih =>
      intro hj i hi
      have hjm : j < m := by omega
      have IH := ih (by omega) i hi
      simp only [numerator]
      rw [mul_sub, mul_smul_comm, IH, sub_mul, smul_mul_assoc, smul_sub]
      rcases lt_trichotomy i j with hij | hij | hij
      · have h1 : E i * (X j * E j) = q⁻¹ • (X j * E j * E i) := by
          rw [← mul_assoc, hEX i j hi hjm hij.ne, mul_assoc, hEE i j hij hjm, mul_smul_comm,
            ← mul_assoc]
        rw [if_pos hij, if_pos (by omega), h1, smul_comm q⁻¹ q⁻¹]
      · subst hij
        have h1 : E i * (X i * E i) = q⁻¹ • (X i * E i * E i) +
            (1 - q⁻¹ * q⁻¹) • (numerator q X E i * E i) := by
          rw [← mul_assoc, hjj i hi, add_mul, smul_mul_assoc, smul_mul_assoc]
        rw [if_neg (lt_irrefl i), if_pos (Nat.lt_succ_self i), h1, smul_smul q⁻¹ q,
          inv_mul_cancel₀ hq, one_smul, smul_smul, sub_smul, one_smul]
        abel
      · have hji : E i * E j = q • (E j * E i) := by
          rw [hEE j i hij hi, smul_smul, mul_inv_cancel₀ hq, one_smul]
        have h1 : E i * (X j * E j) = q • (X j * E j * E i) := by
          rw [← mul_assoc, hEX i j hi hjm hij.ne', mul_assoc, hji, mul_smul_comm, ← mul_assoc]
        rw [if_neg (by omega), if_neg (by omega), h1, smul_comm q⁻¹ q]
  intro i j hi hj
  rw [P (j + 1) (by omega) i hi]
  congr 1
  simp only [Nat.lt_succ_iff]
