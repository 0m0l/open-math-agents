import OMAStatements.S_mo_489410

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i j 1
  have hmul (i j k : Fin 2) : E i j * E j k = E i k := by simp [E]
  have hdiag₀ : diagonal (![1, 0] : Fin 2 → ℂ) = E 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, single]
  have hdiag₁ : diagonal (![0, 1] : Fin 2 → ℂ) = E 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, single]
  constructor
  · intro ψ h
    have h₀ : ψ (E 0 0) = 1 := hdiag₀ ▸ h 1 0
    have h₁ : ψ (E 1 1) = 0 := hdiag₁ ▸ h 0 1
    have he : (1 : ℂ) = 0 := calc
      (1 : ℂ) = ψ (E 0 0) := h₀.symm
      _ = ψ (E 0 1) * ψ (E 1 0) := by rw [← hmul 0 1 0, map_mul]
      _ = ψ (E 1 0) * ψ (E 0 1) := mul_comm _ _
      _ = 0 := by rw [← map_mul, hmul 1 0 1, h₁]
    exact one_ne_zero he
  · intro π h
    have hnil : E 0 1 * E 0 1 = 0 := by
      exact single_mul_single_of_ne (1 : ℂ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
        (by decide) (1 : ℂ)
    have he : π (E 0 1) = 0 := by
      have hh : π (E 0 1) * π (E 0 1) = 0 := by rw [← map_mul, hnil, map_zero]
      exact (mul_eq_zero.mp hh).elim id id
    have h₀ : π (E 0 0) = 1 := h 1
    rw [← hmul 0 1 0, map_mul, he, zero_mul] at h₀
    exact zero_ne_one h₀
