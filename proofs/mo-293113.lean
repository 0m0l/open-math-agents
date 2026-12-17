import OMAStatements.S_mo_293113
import Mathlib
open OMA.S_mo_293113 in
theorem OMA.solution : type_of% @OMA.S_mo_293113.main := by
  have hE : E 1 = 1 - E 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [E, Matrix.single_apply, Matrix.one_apply]
  have hunit : ∀ g : SU2, (g : Matrix (Fin 2) (Fin 2) ℂ) * star (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    fun g => Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  constructor
  · intro N hN g
    let v : Fin (N+1) → Matrix (Fin 2) (Fin 2) ℂ :=
      Fin.cons 1 (fun α => (g α : Matrix (Fin 2) (Fin 2) ℂ) * E 0 * star (g α : Matrix (Fin 2) (Fin 2) ℂ))
    have hle : Submodule.span ℂ (ops g) ≤ Submodule.span ℂ (Set.range v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i, α⟩, rfl⟩
      have h0 : (g α : Matrix (Fin 2) (Fin 2) ℂ) * E 0 * star (g α : Matrix (Fin 2) (Fin 2) ℂ) ∈
          Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨α.succ, by simp [v]⟩
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Submodule.span ℂ (Set.range v) :=
        Submodule.subset_span ⟨0, by simp [v]⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact h0
      · show (g α : Matrix (Fin 2) (Fin 2) ℂ) * E 1 * star (g α : Matrix (Fin 2) (Fin 2) ℂ) ∈ _
        rw [hE, mul_sub, sub_mul, mul_one, hunit]
        exact Submodule.sub_mem _ h1 h0
    have h2 := Submodule.finrank_mono hle
    have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ Fintype.card (Fin (N+1)) :=
      finrank_range_le_card (R := ℂ) v
    rw [Fintype.card_fin] at h3
    omega
  · let M2 : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, -4/5; 4/5, 3/5]
    let M3 : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, 4/5 * Complex.I; 4/5 * Complex.I, 3/5]
    have hM2 : M2 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff,
            Complex.conj_ofNat, Complex.conj_I] <;> norm_num
      · simp [M2, Matrix.det_fin_two_of, Complex.ext_iff]
        norm_num
    have hM3 : M3 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff,
            Complex.conj_ofNat, Complex.conj_I] <;> norm_num
      · simp [M3, Matrix.det_fin_two_of, Complex.ext_iff]
        norm_num
    have hP : M2 * E 0 * star M2 = !![9/25, 12/25; 12/25, 16/25] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M2, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.single_apply,
          Matrix.vecMul, dotProduct,
          Complex.ext_iff, Complex.conj_ofNat, Complex.conj_I] <;> norm_num
    have hQ : M3 * E 0 * star M3 = !![9/25, -(12/25) * Complex.I; 12/25 * Complex.I, 16/25] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M3, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.single_apply,
          Matrix.vecMul, dotProduct,
          Complex.ext_iff, Complex.conj_ofNat, Complex.conj_I] <;> norm_num
    let g : Fin 3 → SU2 := ![1, ⟨M2, hM2⟩, ⟨M3, hM3⟩]
    refine ⟨g, ?_⟩
    have m0 : E 0 ∈ Submodule.span ℂ (ops g) := by
      have := Submodule.subset_span (R := ℂ) (s := ops g) ⟨((0 : Fin 2), (0 : Fin 3)), rfl⟩
      simpa [g] using this
    have m1 : E 1 ∈ Submodule.span ℂ (ops g) := by
      have := Submodule.subset_span (R := ℂ) (s := ops g) ⟨((1 : Fin 2), (0 : Fin 3)), rfl⟩
      simpa [g] using this
    have mP : M2 * E 0 * star M2 ∈ Submodule.span ℂ (ops g) :=
      Submodule.subset_span (R := ℂ) (s := ops g) ⟨((0 : Fin 2), (1 : Fin 3)), rfl⟩
    have mQ : M3 * E 0 * star M3 ∈ Submodule.span ℂ (ops g) :=
      Submodule.subset_span (R := ℂ) (s := ops g) ⟨((0 : Fin 2), (2 : Fin 3)), rfl⟩
    rw [hP] at mP
    rw [hQ] at mQ
    have htop : Submodule.span ℂ (ops g) = ⊤ := by
      rw [eq_top_iff]
      intro M _
      let γ : ℂ := 25 * (M 0 1 + M 1 0) / 24
      let δ : ℂ := -(25 * Complex.I * (M 1 0 - M 0 1) / 24)
      have hM : M = (M 0 0 - 9 * (γ + δ) / 25) • E 0 + (M 1 1 - 16 * (γ + δ) / 25) • E 1 +
          γ • !![(9/25 : ℂ), 12/25; 12/25, 16/25] +
          δ • !![(9/25 : ℂ), -(12/25) * Complex.I; 12/25 * Complex.I, 16/25] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply, γ, δ] <;>
          first | ring1 | linear_combination ((M 1 0 - M 0 1) / 2) * Complex.I_sq |
            linear_combination (-(M 1 0 - M 0 1) / 2) * Complex.I_sq
      rw [hM]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ m0) (Submodule.smul_mem _ _ m1)) (Submodule.smul_mem _ _ mP))
        (Submodule.smul_mem _ _ mQ)
    rw [htop, finrank_top, Module.finrank_matrix]
    simp
