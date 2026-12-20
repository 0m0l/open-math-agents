import OMAReductions.R_mo_512916_R1
import Mathlib.Analysis.Matrix.Order

-- MO 512916, reduction R1.H1: complete dephasing followed by any CP
-- trace-preserving channel is output two-extendible.
-- Proof copied verbatim from the reduction file (dephasing_case).
-- Credit: @jeonbik

open OMA.S_mo_512916 (Choi IsPPTChannel composeChoi OutputTwoExtendible)
open scoped ComplexOrder Kronecker

theorem OMA.solution : OMA.R_mo_512916_R1.H1 := by
  intro n P Q hP hQ htr
  let σ (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Q.submatrix (fun b => (i, b)) (fun b => (i, b))
  have hσ (i : Fin n) : (σ i).PosSemidef := hQ.submatrix _
  let D (k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => if i = k then 1 else 0)
  let T (k : Fin n) : Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℂ :=
    D k ⊗ₖ (σ k ⊗ₖ σ k)
  have hD (k : Fin n) : (D k).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases h : i = k <;> simp [h]
  have hT (k : Fin n) : (T k).PosSemidef :=
    (hD k).kronecker ((hσ k).kronecker (hσ k))
  let E := ∑ k : Fin n, T k
  have hE (i b r j c s : Fin n) : E (i, b, r) (j, c, s) =
      if i = j then σ i b c * σ i r s else 0 := by
    by_cases h : i = j
    · subst j
      simp [E, Matrix.sum_apply, T, D, ite_mul, eq_comm]
    · simp [E, Matrix.sum_apply, T, D, h]
  refine ⟨E, Matrix.posSemidef_sum _ (fun k _ => hT k), ?_, ?_⟩
  · intro i b r j c s
    rw [hE, hE]
    simp only [mul_comm (σ i b c) (σ i r s)]
  · intro i b j c
    simp only [hE, composeChoi, hP]
    by_cases h : i = j
    · subst j
      simp only [true_and, if_true, ← Finset.mul_sum, σ, Matrix.submatrix_apply, htr,
        mul_one, ite_mul, one_mul, zero_mul]
      symm
      calc
        _ = ∑ k : Fin n, (if k = i then Q (k, b) (i, c) else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k = i <;> simp [hk, eq_comm]
        _ = _ := by simp [eq_comm]
    · simp [h]
