import OMAStatements.S_mo_339154
import Mathlib.Tactic.Linarith

open OMA.S_mo_339154

private lemma mem_scalarMat_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ scalarMat n ↔ ∃ c : ℝ, c • (1 : Matrix (Fin n) (Fin n) ℝ) = A :=
  Submodule.mem_span_singleton

theorem OMA.solution : type_of% @OMA.S_mo_339154.main := by
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have htr_one : (1 : Matrix (Fin n) (Fin n) ℝ).trace = (n : ℝ) := by
    simp [Matrix.trace, Matrix.diag]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · refine sup_le ?_ ?_
      · intro A hA
        rcases mem_scalarMat_iff.mp hA with ⟨c, rfl⟩
        change (c • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose = _
        rw [Matrix.transpose_smul, Matrix.transpose_one]
      · intro A hA
        exact hA.1
    · intro A hA
      let c : ℝ := A.trace / (n : ℝ)
      have hsc : c • (1 : Matrix (Fin n) (Fin n) ℝ) ∈ scalarMat n :=
        mem_scalarMat_iff.mpr ⟨c, rfl⟩
      have htl : A - c • (1 : Matrix (Fin n) (Fin n) ℝ) ∈ tracelessSym n := by
        refine ⟨?_, ?_⟩
        · change (A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose = _
          rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA]
        · change (A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = 0
          rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_one]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hn_ne, sub_self]
      have hsum : c • (1 : Matrix (Fin n) (Fin n) ℝ) + (A - c • 1) = A := add_sub_cancel _ _
      rw [← hsum]
      exact Submodule.add_mem_sup hsc htl
  · rw [Submodule.eq_bot_iff]
    intro A ⟨hA1, hA2⟩
    rcases mem_scalarMat_iff.mp hA1 with ⟨c, rfl⟩
    have htr : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = 0 := hA2.2
    rw [Matrix.trace_smul, smul_eq_mul, htr_one] at htr
    have hc : c = 0 := (mul_eq_zero.mp htr).resolve_right hn_ne
    simp [hc]
  · intro hbot
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ scalarMat n :=
      mem_scalarMat_iff.mpr ⟨1, one_smul _ _⟩
    rw [hbot, Submodule.mem_bot] at h1
    have h00 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h00
  · intro hbot
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    let D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun i : Fin n => if i = i0 then (1 : ℝ) else if i = i1 then -1 else 0)
    have hD_mem : D ∈ tracelessSym n := by
      refine ⟨Matrix.diagonal_transpose _, ?_⟩
      change D.trace = 0
      simp only [D, Matrix.trace_diagonal]
      have hsum : (∑ i : Fin n, (if i = i0 then (1 : ℝ) else if i = i1 then -1 else 0)) = 0 := by
        have h2 : (∑ i ∈ Finset.univ.erase i0, (if i = i1 then (-1 : ℝ) else 0)) = -1 := by
          rw [Finset.sum_ite_eq' (Finset.univ.erase i0) i1]
          simp [h01.symm]
        have hsplit : (∑ i : Fin n, if i = i0 then (1 : ℝ) else if i = i1 then -1 else 0) =
            1 + ∑ i ∈ Finset.univ.erase i0, (if i = i1 then (-1 : ℝ) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [(Finset.mem_erase.mp hi).1]
        linarith
      exact hsum
    rw [hbot, Submodule.mem_bot] at hD_mem
    have h00 := congrFun (congrFun hD_mem i0) i0
    simp [D] at h00
  · intro Q
    have hQQ : Q.1 * Q.1.transpose = 1 := Q.2.2
    have hQtQ : Q.1.transpose * Q.1 = 1 := Q.2.1
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      rcases mem_scalarMat_iff.mp hA with ⟨c, rfl⟩
      refine mem_scalarMat_iff.mpr ⟨c, ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]
    · intro A hA
      refine ⟨?_, ?_⟩
      · change (Q.1 * A * Q.1.transpose).transpose = Q.1 * A * Q.1.transpose
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.1,
          Matrix.mul_assoc]
      · change (Q.1 * A * Q.1.transpose).trace = 0
        rw [Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul, hA.2]
    · intro A hA
      change (Q.1 * A * Q.1.transpose).transpose = Q.1 * A * Q.1.transpose
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
        Matrix.mul_assoc]
