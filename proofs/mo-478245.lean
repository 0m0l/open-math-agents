import OMAStatements.S_mo_478245
import Mathlib
open OMA.S_mo_478245 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478245.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 2 0
  have hb : BddAbove ((fun p : Matrix (Fin 2) (Fin 2) ℤ × Fin 2 × Fin 2 => |p.1 p.2.1 p.2.2|) '' ((C : Set _) ×ˢ (Set.univ : Set (Fin 2 × Fin 2)))) :=
    (Set.Finite.image _ (C.finite_toSet.prod Set.finite_univ)).bddAbove
  obtain ⟨M, hM⟩ := hb
  have hM' : ∀ B ∈ C, ∀ i j, |B i j| ≤ M := fun B hB i j =>
    hM ⟨(B, (i, j)), ⟨hB, Set.mem_univ _⟩, rfl⟩
  set m : ℤ := 2 * |M| + 2 with hm
  have hmpos : 0 < m := by positivity
  obtain ⟨B, hBC, U, hU⟩ := hC !![m, 0; 0, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.IsSymm])
    (by intro i; fin_cases i <;> simp [hm] <;> exact ⟨|M| + 1, by ring⟩) (by simp [Matrix.det_fin_two])
  have hB : B = ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) * !![m, 0; 0, 0] * ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ).transpose := by
    rw [hU]
    have h1 : ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by simp
    have h2 : (U : Matrix (Fin 2) (Fin 2) ℤ).transpose * ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ).transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc B = (((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ)) * B * ((U : Matrix (Fin 2) (Fin 2) ℤ).transpose * ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ).transpose) := by rw [h1, h2]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hz : B = 0 := by
    ext i j
    have hd : m ∣ B i j := by
      refine ⟨((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) i 0 * ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) j 0, ?_⟩
      rw [hB]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hlt : |B i j| < m := by
      have := hM' B hBC i j
      have := abs_nonneg M
      have : |M| = M ∨ |M| = -M := abs_choice M
      have := le_abs_self M
      omega
    obtain ⟨c, hc⟩ := hd
    rw [hc] at hlt ⊢
    rw [abs_mul, abs_of_pos hmpos] at hlt
    have : c = 0 := by
      by_contra hc0
      have : 1 ≤ |c| := Int.one_le_abs hc0
      nlinarith
    simp [this]
  rw [hz] at hU
  have := congrFun (congrFun hU 0) 0
  simp at this
  omega
