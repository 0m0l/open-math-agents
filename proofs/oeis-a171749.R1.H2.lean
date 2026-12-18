import OMAReductions.R_oeis_a171749_R1
import Mathlib

open Polynomial in
theorem OMA.solution : OMA.R_oeis_a171749_R1.H2 := by
  have hprim : (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).IsPrimitive := by
    intro r hr
    obtain ⟨q, hq⟩ := hr
    have h1 := congrArg (fun p => Polynomial.coeff p 1) hq
    have h0 := congrArg (fun p => Polynomial.coeff p 0) hq
    simp [coeff_C_mul, coeff_X, coeff_C, coeff_X_pow] at h1 h0
    have hd7 : r ∣ 7 := ⟨q.coeff 1, h1.symm ▸ rfl⟩
    have hd2 : r ∣ 2 := ⟨q.coeff 0, h0.symm ▸ rfl⟩
    have : r ∣ 1 := by
      have := dvd_sub (dvd_mul_of_dvd_right hd2 3) hd7
      simpa using this
    exact isUnit_of_dvd_one this
  show Irreducible (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X])
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]
    have : (Polynomial.map (Int.castRingHom ℚ) (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X])).natDegree = 2 := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
      norm_num
      compute_degree!
    omega
  · intro x hx
    simp [IsRoot] at hx
    have hsq : IsSquare ((17 : ℕ) : ℚ) := ⟨8 * x + 7, by push_cast; nlinarith⟩
    rw [Rat.isSquare_natCast_iff] at hsq
    obtain ⟨r, hr⟩ := hsq
    have hr5 : r ≤ 5 := by nlinarith
    interval_cases r <;> omega
