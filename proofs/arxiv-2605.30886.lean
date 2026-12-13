import OMAStatements.S_arxiv_2605_30886
import Mathlib

namespace OMA.P_arxiv_2605_30886

open Matrix

theorem trace_mul_vecMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    (A * vecMulVec a b).trace = b ⬝ᵥ (A *ᵥ a) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem trace_mul_psd_nonneg {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (hS : S.PosSemidef) : 0 ≤ (A * S).trace := by
  obtain ⟨m, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hS
  rw [hw, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [trace_mul_vecMulVec]
  have h := hA.dotProduct_mulVec_nonneg (w i)
  simpa using h

theorem solution_main : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c hQ hv hQv hpsd hc candidate
  have hqv : (Q * vecMulVec v v).trace = eig := by
    rw [trace_mul_vecMulVec, hQv, dotProduct_smul, hv, smul_eq_mul, mul_one]
  have key : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → (Q * S).trace ≤ eig * S.trace := by
    intro S hS
    have h := trace_mul_psd_nonneg _ S hpsd hS
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have hvv : (vecMulVec v v).trace = 1 := by rw [trace_vecMulVec, hv]
  by_cases he : 0 < eig
  · have hcand : candidate = c • vecMulVec v v := if_pos he
    rw [hcand]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := Matrix.posSemidef_vecMulVec_self_star v
      simp only [star_trivial] at this
      exact this.smul hc
    · rw [Matrix.trace_smul, hvv, smul_eq_mul, mul_one]
    · intro S hS hSc
      rw [Matrix.mul_smul, Matrix.trace_smul, hqv, smul_eq_mul]
      have := key S hS
      nlinarith
    · intro _
      rw [Matrix.trace_smul, hvv, smul_eq_mul, mul_one]
  · have hcand : candidate = 0 := if_neg he
    rw [hcand]
    refine ⟨Matrix.PosSemidef.zero, ?_, ?_, ?_⟩
    · simpa using hc
    · intro S hS _
      rw [Matrix.mul_zero, Matrix.trace_zero]
      have h1 := key S hS
      have h2 := hS.trace_nonneg
      nlinarith
    · intro h
      exact absurd h he

end OMA.P_arxiv_2605_30886

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main :=
  OMA.P_arxiv_2605_30886.solution_main
