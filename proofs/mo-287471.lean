import OMAStatements.S_mo_287471
import Mathlib

open Polynomial ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_287471.main := by
  intro n hn
  refine ⟨1, fun _ => X ^ 2 + 1, ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.map_one _ (by simp) (by simp)]
    exact Matrix.PosDef.one
  · intro t
    rw [Matrix.diagonal_map (by simp)]
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have : eval (t : ℂ) (X ^ 2 + 1 : ℂ[X]) = ((t ^ 2 + 1 : ℝ) : ℂ) := by simp
    rw [this]
    exact Complex.zero_lt_real.2 (by positivity)
  · rintro ⟨U, hU⟩
    have h := congrArg Matrix.det hU
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    have hd : (X ^ 2 + 1 : ℂ[X]) ^ n ∣ 1 :=
      ⟨U.det * (U.map (Polynomial.map (starRingEnd ℂ))).det, by linear_combination h⟩
    have hu : IsUnit ((X ^ 2 + 1 : ℂ[X]) ^ n) := isUnit_of_dvd_one hd
    rw [isUnit_pow_iff (by omega)] at hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    have h2 : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    omega
