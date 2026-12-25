import OMAStatements.S_mo_272058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272058.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ r₁ r₂ hr₁ hr₂
    have h1 : (0 : ℚ) < (r₁ : ℚ) := by exact_mod_cast hr₁
    have h2 : (0 : ℚ) < (r₂ : ℚ) := by exact_mod_cast hr₂
    have h12 : (0 : ℚ) < ((r₁ + r₂ : ℕ) : ℚ) := by exact_mod_cast Nat.add_pos_left hr₁ r₂
    constructor
    · rw [div_le_div_iff₀ h1 h12]
      push_cast
      constructor
      · intro h
        have hq : (r₂ : ℚ) * (d₁ : ℚ) - (r₁ : ℚ) * (d₂ : ℚ) ≤ 0 := by linarith
        exact_mod_cast hq
      · intro h
        have hq : (r₂ : ℚ) * (d₁ : ℚ) - (r₁ : ℚ) * (d₂ : ℚ) ≤ 0 := by exact_mod_cast h
        linarith
    · rw [div_le_div_iff₀ h12 h2]
      push_cast
      constructor
      · intro h
        have hq : (r₂ : ℚ) * (d₁ : ℚ) - (r₁ : ℚ) * (d₂ : ℚ) ≤ 0 := by linarith
        exact_mod_cast hq
      · intro h
        have hq : (r₂ : ℚ) * (d₁ : ℚ) - (r₁ : ℚ) * (d₂ : ℚ) ≤ 0 := by exact_mod_cast h
        linarith
  · intro K _ A
    have hcp : A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
      rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne A 0 1 (by decide),
        Matrix.charmatrix_apply_ne A 1 0 (by decide), map_add, map_sub, map_mul, map_neg]
      ring
    refine ⟨?_, fun htr hdet ↦ ?_⟩
    · rw [hcp]
      constructor
      · intro heq
        have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) heq
        have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) heq
        have hrhs : (Polynomial.X - 1 : Polynomial K) ^ 2 =
            Polynomial.X ^ 2 - Polynomial.C (2 : K) * Polynomial.X + Polynomial.C (1 : K) := by
          simp [map_ofNat]; ring
        rw [hrhs] at hc1 hc0
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc1 hc0
        norm_num at hc1 hc0
        exact ⟨hc1, hc0⟩
      · rintro ⟨htr, hdet⟩
        rw [htr, hdet, map_ofNat, map_one]; ring
    · have hch := Matrix.aeval_self_charpoly A
      rw [hcp, htr, hdet, map_ofNat, map_one, show Polynomial.X ^ 2 - (2 : Polynomial K) * Polynomial.X + 1 =
        (Polynomial.X - 1) ^ 2 by ring] at hch
      simpa using hch
  · intro R _ b₁ b₂
    constructor
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [add_comm]
    · ext i j
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
