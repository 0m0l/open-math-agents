import OMAStatements.S_mo_100387

/-!
Christopher Hillenbrand's source answer rewrites the equation as the identity
plus a compression of the diagonal part of PSPᵀ. We prove nonnegativity of
that diagonal via a finite minimum argument. The coefficient of its j-th
entry in its i-th equation is Gᵢⱼ² for the projection G = PPᵀ. Its row sum
is Gᵢᵢ, which lies in [0,1]. A negative minimum contradicts this equation.

The final auxiliary lemma verifies the failure of unconditional existence
observed by Will Sawin in the source comments.
Source: https://mathoverflow.net/questions/100387
-/

namespace OMA.S_mo_100387

open Matrix Finset

private lemma first_columns_isometry {n r : ℕ} (hr : r ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.transpose*Q = 1) :
    (firstColumns hr Q).transpose * firstColumns hr Q = 1 := by
  ext i j
  have h := congrFun (congrFun hQ (Fin.castLE hr i)) (Fin.castLE hr j)
  simpa [firstColumns, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h

private lemma remove_diagonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (mask n).hadamard M = M - Matrix.diagonal (fun i => M i i) := by
  ext i j
  by_cases h : i=j <;> simp [mask, Matrix.hadamard_apply, h]

/-- A minimum principle for the diagonal entries of the compressed equation. -/
private lemma diagonal_nonneg {n : ℕ} [Nonempty (Fin n)]
    (G : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (hg : ∀ i, (∑ j, (G i j)^2) = G i i)
    (ht : ∀ i, t i = G i i + ∑ j, (G i j)^2*t j) :
    ∀ i, 0 ≤ t i := by
  classical
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ t Finset.univ_nonempty
  have hle (j) := hmin j (mem_univ j)
  have hs : (G i i)^2 ≤ G i i := by
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (G i j)) (mem_univ i)).trans_eq (hg i)
  have hge : 0 ≤ G i i := le_trans (sq_nonneg _) hs
  have h1 : G i i ≤ 1 := by nlinarith [sq_nonneg (G i i-1)]
  have hsum : G i i*t i ≤ ∑ j, (G i j)^2*t j := by
    rw [← hg i, Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (sq_nonneg _))
  have hti : 0 ≤ t i := by
    by_contra! hneg
    by_cases hz : G i i = 0
    · have := ht i
      rw [hz, zero_mul] at hsum
      linarith
    · have hpos := lt_of_le_of_ne hge (Ne.symm hz)
      have hab := mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr hneg.le)
      linarith [ht i, show t i ≤ G i i*t i by nlinarith]
  exact fun j => hti.trans (hle j)

theorem solution_posDef {n r : ℕ} [Nonempty (Fin n)]
    (P : Matrix (Fin n) (Fin r) ℝ) (hP : P.transpose*P = 1)
    (S : Matrix (Fin r) (Fin r) ℝ)
    (h : P.transpose * ((mask n).hadamard (P*S*P.transpose)) * P = 1) :
    S.PosDef := by
  classical
  let G := P*P.transpose
  let t (i : Fin n) := (P*S*P.transpose) i i
  have hclean : P.transpose * (P*S*P.transpose) * P = S := by
    calc
      _ = (P.transpose*P)*S*(P.transpose*P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP, Matrix.one_mul, Matrix.mul_one]
  have hS : S = 1+P.transpose*(Matrix.diagonal t)*P := by
    rw [remove_diagonal, Matrix.mul_sub, Matrix.sub_mul, hclean] at h
    exact sub_eq_iff_eq_add.mp h
  have hG : G*G = G := by
    change (P*P.transpose)*(P*P.transpose)=P*P.transpose
    calc
      _ = P*(P.transpose*P)*P.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP, Matrix.mul_one]
  have hsym (i j : Fin n) : G j i = G i j := by
    change (P*P.transpose) j i = (P*P.transpose) i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hg (i : Fin n) : (∑ j, (G i j)^2) = G i i := by
    have he := congrFun (congrFun hG i) i
    rw [Matrix.mul_apply] at he
    simpa only [hsym i, sq] using he
  have hcompress : P*S*P.transpose = G+G*Matrix.diagonal t*G := by
    conv_lhs => rw [hS]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, G, Matrix.mul_assoc]
  have ht (i : Fin n) : t i = G i i + ∑ j, (G i j)^2*t j := by
    change (P*S*P.transpose) i i = _
    rw [hcompress, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, hsym i j]
    ring
  have hdiag : (Matrix.diagonal t).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (diagonal_nonneg G t hg ht)
  have hps := hdiag.conjTranspose_mul_mul_same P
  rw [hS]
  apply Matrix.PosDef.one.add_posSemidef
  simpa using hps


/-- Will Sawin's observation from the source comments. For the first two
columns of the identity, the left side always has a zero first diagonal entry. -/
theorem identity_has_no_solution (S : Matrix (Fin 2) (Fin 2) ℝ) :
    let P := firstColumns (by decide : 2 ≤ 3) (1 : Matrix (Fin 3) (Fin 3) ℝ)
    P.transpose * ((mask 3).hadamard (P*S*P.transpose)) * P ≠ 1 := by
  intro P h
  have pc (k : Fin 3) : P k 0 = if k=0 then 1 else 0 := by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) k 0 = _
    simp [Matrix.one_apply]
  have extract (M : Matrix (Fin 3) (Fin 3) ℝ) : (P.transpose*M*P) 0 0 = M 0 0 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, pc, mul_ite, ite_mul]
  have he := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  rw [extract] at he
  norm_num [Matrix.hadamard_apply, mask] at he

end OMA.S_mo_100387

open OMA.S_mo_100387 in
theorem OMA.solution : type_of% @OMA.S_mo_100387.main := by
  intro n r hr h Q hQ S _ P heq
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact solution_posDef _ (first_columns_isometry h.le Q hQ) S heq
