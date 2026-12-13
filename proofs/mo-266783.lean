import OMAStatements.S_mo_266783
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_266783.main := by
  intro K _ _ _
  obtain ⟨ω, hω⟩ : ∃ ω : K, ω ^ 2 + ω + 1 = 0 := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K)
      (by
        have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).degree = 2 := by compute_degree!
        rw [this]; decide)
    exact ⟨x, by simpa using hx⟩
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hω0 : ω ≠ 0 := by
    rintro rfl; simp at hω
  have hinv : (ω ^ 2)⁻¹ = ω := inv_eq_of_mul_eq_one_right (by linear_combination (ω - 1) * hω)
  have hfp : (1 : K) + ω ^ 2 = ω := by linear_combination hω - ω * h2
  have hgq : ω + ω ^ 2 = 1 := by linear_combination hω - h2
  have hgp : ω + ω ^ 2 * ω ^ 2 = 0 := by linear_combination (-ω + ω ^ 2) * hω + ω * h2
  refine ⟨![ω ^ 2, 1], ![1, 1], C 1 + X 0, C ω + C (ω ^ 2) * X 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hω0]
  · intro h
    have := congrFun h 0
    simp only [Matrix.cons_val_zero] at this
    have : ω = 0 := by linear_combination hω - this - h2
    exact hω0 this
  · intro h
    have := congrArg (eval ![ω ^ 2, 1]) h
    simp at this
    rw [hfp, hgp] at this
    exact hω0 this
  · intro z
    simp [div_eq_mul_inv, hinv]
    linear_combination ((-4) * z 0 + (-1) * z 0 ^ 2 + 2 * ω * z 0 + (-2) * ω * z 0 ^ 2 + ω ^ 2 * z 0 ^ 2) * hω
      + (3 * z 0 + z 0 ^ 2 - ω + ω * z 0 ^ 2) * h2
  · intro z
    simp
    linear_combination (1 + (-4) * z 0 + (-1) * z 0 ^ 2 + (-1) * ω + 2 * ω * z 0 + (-1) * ω * z 0 ^ 2) * hω
      + (3 * z 0 + z 0 ^ 2 - ω + ω * z 0 ^ 2) * h2
  · simp; linear_combination h2
  · simp; linear_combination hgp
  · simp; rw [hfp]; exact hω0
  · simp; rw [hgq]; exact one_ne_zero
