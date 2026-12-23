import OMAStatements.S_mo_480508
open Matrix
/-- For n=1 stability is vacuous; for n≥2 the identity line is an Ad-invariant integral subbundle of degree 0 = deg Ad(E), violating stability. -/
theorem OMA.solution : type_of% @OMA.S_mo_480508.main := by
  intro X K L _ _ ι O h0 h1 deg hdeg n hn g
  constructor
  · intro hS
    by_contra hne
    have hn2 : 1 < n * n := by
      have h2 : 2 ≤ n := by omega
      have := Nat.mul_le_mul h2 h2
      omega
    have key := hS 1 one_pos (by simpa using hn2)
      (Matrix.of fun ij _ => if ij.1 = ij.2 then 1 else 0) (fun _ => 1) ?_
    · have hd : ∀ x, ((OMA.S_mo_480508.adjoint (g x)).det) = 1 := by
        intro x
        unfold OMA.S_mo_480508.adjoint
        rw [Matrix.det_kronecker, Matrix.det_transpose, ← mul_pow, ← Matrix.det_mul,
          Units.inv_mul, Matrix.det_one, one_pow]
      simp only [Units.val_one, Matrix.det_one, hd, hdeg] at key
      simp at key
    · intro x
      refine ⟨Matrix.of fun ij _ => if ij.1 = ij.2 then 1 else 0,
        Matrix.of fun _ ij => if ij = ((⟨0, hn⟩ : Fin n), (⟨0, hn⟩ : Fin n)) then 1 else 0,
        fun i j => by simp only [Matrix.of_apply]; split_ifs <;> simp [h0, h1],
        fun i j => by simp only [Matrix.of_apply]; split_ifs <;> simp [h0, h1], ?_, ?_⟩
      · ext a b
        simp only [Matrix.mul_apply, Matrix.of_apply]
        rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b, Matrix.one_apply_eq,
          Finset.sum_eq_single ((⟨0, hn⟩ : Fin n), (⟨0, hn⟩ : Fin n))]
        · simp
        · intro p _ hp; simp [hp]
        · simp
      · ext ij c
        obtain ⟨i, j⟩ := ij
        rw [Units.val_one, Matrix.mul_one]
        simp only [OMA.S_mo_480508.adjoint, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Matrix.of_apply, Matrix.map_apply, Fintype.sum_prod_type, Matrix.transpose_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have := congrArg (fun M => M j i) (g x).mul_inv
        simp only [Matrix.mul_apply] at this
        rw [Finset.sum_congr rfl (fun k _ => mul_comm _ _), this, Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
  · rintro rfl
    intro r hr hr1
    simp at hr1
    omega
