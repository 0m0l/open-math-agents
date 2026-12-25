import OMAStatements.S_mo_99575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99575.main := by
  have hsq : ∀ {G K : Type} [Group G] [Field K] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K)
      (c : G), c ^ 2 = 1 → (ρ c).1 * (ρ c).1 = 1 := by
    intro G K _ _ ρ c hc
    have h1 : (ρ c) ^ 2 = 1 := by rw [← map_pow, hc, map_one]
    have h2 := congrArg Units.val h1
    simpa [sq] using h2
  refine ⟨?_, ?_, ?_⟩
  · intro G K _ _ ρ c hc
    have hd2 : (ρ c).1.det ^ 2 = 1 := by
      rw [sq, ← Matrix.det_mul, hsq ρ c hc, Matrix.det_one]
    exact sq_eq_one_iff.mp hd2
  · intro G K _ _ ρ c hc h2
    refine ⟨fun ⟨h1, hm1⟩ ↦ h2 (by linear_combination h1.symm.trans hm1), fun hdet ↦ ?_⟩
    set A : Matrix (Fin 2) (Fin 2) K := (ρ c).1
    have hA2 : A * A = 1 := hsq ρ c hc
    have htr : A.trace = 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hA2
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hA2
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hA2
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) hA2
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] at h00 h01 h10 h11
      rw [Matrix.det_fin_two] at hdet
      rw [Matrix.trace_fin_two]
      have hprod1 : (A 0 0 + A 1 1) * A 0 1 = 0 := by linear_combination h01
      have hprod2 : (A 0 0 + A 1 1) * A 1 0 = 0 := by linear_combination h10
      by_contra hne
      have hb0 : A 0 1 = 0 := (mul_eq_zero.mp hprod1).resolve_left hne
      have hc0 : A 1 0 = 0 := (mul_eq_zero.mp hprod2).resolve_left hne
      rw [hb0, hc0, mul_zero, add_zero] at h00
      rw [hb0, hc0, mul_zero, zero_add] at h11
      rw [hb0, hc0, mul_zero, sub_zero] at hdet
      have hsum_sq : (A 0 0 + A 1 1) ^ 2 = 0 := by linear_combination h00 + h11 + 2 * hdet
      exact hne (sq_eq_zero_iff.mp hsum_sq)
    refine ⟨htr, ?_⟩
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne A 0 1 (by decide),
      Matrix.charmatrix_apply_ne A 1 0 (by decide)]
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hdet
    have hch : Polynomial.C (A 0 0) * Polynomial.C (A 1 1) - Polynomial.C (A 0 1) * Polynomial.C (A 1 0) =
        Polynomial.C (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      simp only [map_sub, map_mul]
    have htrC : Polynomial.C (A 0 0) + Polynomial.C (A 1 1) = 0 := by
      rw [← map_add, htr, map_zero]
    rw [hdet] at hch
    calc (Polynomial.X - Polynomial.C (A 0 0)) * (Polynomial.X - Polynomial.C (A 1 1)) -
          (-Polynomial.C (A 0 1)) * (-Polynomial.C (A 1 0))
        = Polynomial.X ^ 2 - (Polynomial.C (A 0 0) + Polynomial.C (A 1 1)) * Polynomial.X +
            (Polynomial.C (A 0 0) * Polynomial.C (A 1 1) - Polynomial.C (A 0 1) * Polynomial.C (A 1 0)) := by ring
      _ = Polynomial.X ^ 2 - 1 := by rw [htrC, hch]; simp [sub_eq_add_neg]
  · intro G K _ _ _ ρ c
    have hm1 : (-1 : K) = 1 := by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      linear_combination -h2
    rw [hm1]
