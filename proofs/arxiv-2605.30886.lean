import OMAStatements.S_arxiv_2605_30886

namespace OMA.Aux2605_30886

open Matrix
open scoped MatrixOrder

theorem trace_mul_nonneg {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hS : S.PosSemidef) : 0 ≤ (A * S).trace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc]
  have := hA.mul_mul_conjTranspose_same B
  rw [Matrix.star_eq_conjTranspose] at *
  exact (hA.mul_mul_conjTranspose_same B).trace_nonneg
end OMA.Aux2605_30886

open Matrix in
open OMA.S_arxiv_2605_30886 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c hQ hv hQv hpsd hc
  have hbound : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef →
      (Q * S).trace ≤ eig * S.trace := by
    intro S hS
    have h := OMA.Aux2605_30886.trace_mul_nonneg hpsd hS
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have hvv : (vecMulVec v v).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  have htr : (vecMulVec v v).trace = 1 := by rw [Matrix.trace_vecMulVec, hv]
  have hQvv : (Q * vecMulVec v v).trace = eig := by
    rw [Matrix.mul_vecMulVec, hQv, Matrix.trace_vecMulVec, smul_dotProduct, hv, smul_eq_mul,
      mul_one]
  simp only
  split_ifs with he
  · refine ⟨hvv.smul hc, ?_, ?_, fun _ => ?_⟩
    · rw [Matrix.trace_smul, htr, smul_eq_mul, mul_one]
    · intro S hS hSc
      rw [Matrix.mul_smul, Matrix.trace_smul, hQvv, smul_eq_mul]
      have := hbound S hS
      nlinarith
    · rw [Matrix.trace_smul, htr, smul_eq_mul, mul_one]
  · refine ⟨Matrix.PosSemidef.zero, by simpa using hc, ?_, fun h => absurd h he⟩
    intro S hS _
    have := hbound S hS
    have := hS.trace_nonneg
    rw [Matrix.mul_zero, Matrix.trace_zero]
    nlinarith
