import OMAStatements.S_mo_88159

open OMA.S_mo_88159 MvPolynomial

namespace OMA.P_mo_88159

lemma chain {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (j : Fin k)
    (P : MvPolynomial (Fin k) ℝ) :
    pderiv j (aeval (fun i => ∑ l, C (A i l) * X l) P) =
      ∑ i, C (A i j) * aeval (fun i => ∑ l, C (A i l) * X l) (pderiv i P) := by
  classical
  let F : MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin k) ℝ :=
    aeval (fun i => ∑ l, C (A i l) * X l)
  change pderiv j (F P) = ∑ i, C (A i j) * F (pderiv i P)
  have hX (n : Fin k) : pderiv j (F (X n)) = C (A n j) := by
    simp only [F, aeval_X, map_sum, pderiv_C_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ h
      simp [pderiv_X_of_ne h]
    · simp
  refine MvPolynomial.induction_on (motive := fun p =>
    pderiv j (F p) = ∑ i, C (A i j) * F (pderiv i p)) P ?_ ?_ ?_
  · intro a
    simp [F]
  · intro p q hp hq
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  · intro p n hp
    simp only [map_mul, pderiv_mul, hp, hX, map_add, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc]
    · rw [Finset.sum_eq_single n]
      · simp [mul_comm]
      · intro i _ h
        simp [pderiv_X_of_ne (Ne.symm h)]
      · simp

end OMA.P_mo_88159

open OMA.P_mo_88159

theorem OMA.solution : type_of% @OMA.S_mo_88159.main := by
  classical
  intro k Q P
  let A : Matrix (Fin k) (Fin k) ℝ := Q.1
  let F : MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin k) ℝ :=
    aeval (fun i => ∑ j, C (A i j) * X j)
  have h (j : Fin k) (p : MvPolynomial (Fin k) ℝ) :
      pderiv j (F p) = ∑ i, C (A i j) * F (pderiv i p) := chain A j p
  have hA : A * A.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (A := A)).mp Q.property
  have hrow (i l : Fin k) :
      (∑ j, C (A i j) * C (A l j) : MvPolynomial (Fin k) ℝ) =
        if i = l then 1 else 0 := by
    have hi := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M i l) hA
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hi
    simp only [← map_mul, ← map_sum, hi]
    split_ifs <;> simp
  change (∑ j, pderiv j (pderiv j (F P))) = F (∑ i, pderiv i (pderiv i P))
  simp_rw [map_sum F]
  calc
    (∑ j, pderiv j (pderiv j (F P))) =
        ∑ j, ∑ i, ∑ l, (C (A i j) * C (A l j)) * F (pderiv l (pderiv i P)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [h j P, map_sum]
      simp_rw [pderiv_C_mul, h j, Finset.mul_sum, ← mul_assoc]
    _ = ∑ i, ∑ l, ∑ j, (C (A i j) * C (A l j)) * F (pderiv l (pderiv i P)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, F (pderiv i (pderiv i P)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [← Finset.sum_mul, hrow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hne
        simp [Ne.symm hne]
      · simp
