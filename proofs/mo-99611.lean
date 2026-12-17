import OMAStatements.S_mo_99611

open OMA.S_mo_99611

namespace OMA.P_mo_99611

lemma modal_sym {n : ℕ} (U : Mat n) (d : Fin n → ℝ) :
    (modal U d).transpose = modal U d := by
  simp only [modal, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, mul_assoc]

lemma modal_product {n : ℕ} (V : Mat n) (hv : V.transpose * V = 1)
    (d e : Fin n → ℝ) :
    modal V d * modal V e = modal V (fun i => d i * e i) := by
  calc
    modal V d * modal V e =
        V * Matrix.diagonal d * (V.transpose * V) * Matrix.diagonal e * V.transpose := by
      simp only [modal, mul_assoc]
    _ = modal V (fun i => d i * e i) := by
      rw [hv, mul_one, mul_assoc V, Matrix.diagonal_mul_diagonal]
      rfl

lemma trace_sq_nonneg {n : ℕ} (M : Mat n) (hM : M.transpose = M) :
    0 ≤ Matrix.trace (M * M) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  have hij : M j i = M i j := congrArg (fun X : Mat n => X i j) hM
  rw [hij]
  exact mul_self_nonneg _

end OMA.P_mo_99611

open OMA.P_mo_99611

theorem OMA.solution : type_of% @OMA.S_mo_99611.main := by
  intro n k hk A B U V σ γ hB hσ hs hg hU hV hA hAB
  let Ak := modal U (head k σ)
  let C := modal V (head k γ)
  let E := A - Ak
  change -(1 / 4 : ℝ) * Matrix.trace (E * E) ≤ Matrix.trace (C * (Ak + B))
  have hCs : C.transpose = C := modal_sym _ _
  have hEs : E.transpose = E := by
    dsimp [E]
    rw [Matrix.transpose_sub, hA, modal_sym, show Ak.transpose = Ak from modal_sym _ _]
  have hprod : C * (A + B) = C * C := by
    dsimp [C]
    rw [hAB, modal_product V hV, modal_product V hV]
    congr 1
    funext i
    by_cases hi : i.val < k <;> simp [head, hi]
  have hlin : Ak + B = (A + B) - E := by
    dsimp [E]
    abel
  rw [hlin, mul_sub C (A + B) E, Matrix.trace_sub, hprod]
  have hD : (C - (1 / 2 : ℝ) • E).transpose = C - (1 / 2 : ℝ) • E := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hCs, hEs]
  have hpos := trace_sq_nonneg _ hD
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hpos
  rw [Matrix.trace_mul_comm E C] at hpos
  linarith
