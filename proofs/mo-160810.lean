import OMAStatements.S_mo_160810
import Mathlib

/-- Expand using the quadratic relation and q⁻¹ q = 1; the rank-2 identities are ring identities componentwise. -/
theorem OMA.solution : type_of% @OMA.S_mo_160810.main := by
  refine ⟨?_, ?_⟩
  · intro R A _ _ _ q T hT
    have hq : (↑q⁻¹ : R) * (q : R) = 1 := q.inv_mul
    have hc : (↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R)) = 0 := by linear_combination hq
    have hT2 : (↑q⁻¹ : R) • (T * T) - (1 - (↑q⁻¹ : R)) • T = 1 := by
      rw [hT]
      have : (↑q⁻¹ : R) • (((q : R) - 1) • T + (q : R) • (1 : A)) - (1 - (↑q⁻¹ : R)) • T
          = ((↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R))) • T + ((↑q⁻¹ : R) * (q : R)) • (1 : A) := by
        module
      rw [this, hc, hq, zero_smul, zero_add, one_smul]
    intro Tinv
    constructor
    · show T * ((↑q⁻¹ : R) • T - (1 - (↑q⁻¹ : R)) • (1 : A)) = 1
      rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
      exact hT2
    · show ((↑q⁻¹ : R) • T - (1 - (↑q⁻¹ : R)) • (1 : A)) * T = 1
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
      exact hT2
  · intro R _ q a z hz
    have hq : (↑q⁻¹ : R) * (q : R) = 1 := q.inv_mul
    intro e T Tinv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w
      simp only [OMA.S_mo_160810.heckeMul]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
    · intro u v
      simp only [OMA.S_mo_160810.heckeMul]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
    · intro u
      constructor
      · simp only [OMA.S_mo_160810.heckeMul, e]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
      · simp only [OMA.S_mo_160810.heckeMul, e]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
    · simp only [OMA.S_mo_160810.heckeMul, T]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
    · simp only [OMA.S_mo_160810.heckeMul, T, Tinv, e]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination hq
      · ring
    · simp only [OMA.S_mo_160810.heckeMul, OMA.S_mo_160810.markov2, T]
      ring
    · simp only [OMA.S_mo_160810.markov2, Tinv]
      linear_combination ((↑q⁻¹ : R) * z) * hz
