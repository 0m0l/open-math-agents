import OMAStatements.S_mo_105627
import Mathlib

open OMA.S_mo_105627 in
theorem OMA.solution : type_of% @OMA.S_mo_105627.main := by
  have hmat : ∀ z : ℂ, algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - !![1, 1; 0, 1] =
      !![z - 1, -1; 0, z - 1] := by
    intro z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
  have hU : ∀ z : ℂ,
      IsUnit (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - !![1, 1; 0, 1]) ↔ z ≠ 1 := by
    intro z
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hmat z, Matrix.det_fin_two_of]
    constructor
    · intro h h1
      apply h
      rw [h1]
      ring
    · intro h h1
      apply h
      have h2 : (z - 1) ^ 2 = 0 := by
        rw [← h1]
        ring
      exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
  have hS : spectrum ℂ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = {1} := by
    ext z
    rw [spectrum.mem_iff, hU z, Set.mem_singleton_iff, not_not]
  have hR : spectralRadius ℂ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simp [spectralRadius, hS]
  refine ⟨!![1, 1; 0, 1], 1, 1, ?_, ?_, ⟨mul_one 1, by rw [mul_one, one_mul], ?_, ?_⟩, ?_⟩
  · rw [hR]
    exact one_pos
  · ext z
    show (z ∈ spectrum ℂ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ((‖z‖₊ : ENNReal) = spectralRadius ℂ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ))) ↔
      z ∈ ({1} : Set ℂ)
    rw [hS, hR, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [h]
      simp
  · intro z
    rw [mul_one, sub_self, add_zero, hU z, Set.mem_singleton_iff, not_not]
  · intro z
    rw [sub_self, mul_zero, zero_add, hS]
    constructor
    · intro h
      exact absurd h.1 h.2
    · intro h
      exact absurd isUnit_one h
  · rw [sub_self, mul_zero, zero_add, one_smul]
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
