import OMAStatements.S_mo_71551

open Matrix Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71551.main) := by
  intro h
  set r : ℝ := (Real.sqrt 5)⁻¹ with hr_def
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hr_sq : r * r = (5 : ℝ)⁻¹ := by
    rw [hr_def, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  set s : ℂ := (r : ℂ) with hs_def
  have hs_conj : (starRingEnd ℂ) s = s := by
    simp [hs_def]
  have hs_sq : s * s = (5 : ℂ)⁻¹ := by
    rw [hs_def, ← Complex.ofReal_mul, hr_sq]
    norm_num
  have hs_sq' : s ^ 2 = (5 : ℂ)⁻¹ := by
    rw [sq]; exact hs_sq
  let g₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 0, 1]
  let g₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), I; 0, 1]
  let u₁ : Matrix (Fin 2) (Fin 2) ℂ := s • !![(2 : ℂ), 1; -1, 2]
  let p₁ : Matrix (Fin 2) (Fin 2) ℂ := s • !![(2 : ℂ), 1; 1, 3]
  let u₂ : Matrix (Fin 2) (Fin 2) ℂ := s • !![(2 : ℂ), I; I, 2]
  let p₂ : Matrix (Fin 2) (Fin 2) ℂ := s • !![(2 : ℂ), I; -I, 3]
  have hg₁ : OMA.S_mo_71551.IsSL2C g₁ := by
    simp [OMA.S_mo_71551.IsSL2C, g₁, Matrix.det_fin_two]
  have hg₂ : OMA.S_mo_71551.IsSL2C g₂ := by
    simp [OMA.S_mo_71551.IsSL2C, g₂, Matrix.det_fin_two]
  have hcomm : g₁ * g₂ = g₂ * g₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g₁, g₂, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hu₁ : OMA.S_mo_71551.IsSU2 u₁ := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [u₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hs_conj, map_ofNat] <;>
        (ring_nf; try simp [hs_sq']; try norm_num)
    · simp only [u₁, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
      norm_num
      rw [hs_sq']
      norm_num
  have hu₂ : OMA.S_mo_71551.IsSU2 u₂ := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [u₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hs_conj, map_ofNat] <;>
        (ring_nf; try simp [Complex.I_sq, hs_sq']; try ring_nf; try norm_num)
    · simp only [u₂, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
      norm_num [Complex.I_sq]
      rw [hs_sq']
      norm_num
  have hp₁ : OMA.S_mo_71551.IsHermPosDef p₁ := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p₁, Matrix.conjTranspose_apply, hs_conj]
    · intro v hv
      have hnz : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 := by
        by_contra hle
        apply hv
        ext i
        fin_cases i <;> apply Complex.ext <;> dsimp <;> nlinarith
      have hval : (star v ⬝ᵥ p₁.mulVec v).re =
          r * (2 * ((v 0).re ^ 2 + (v 0).im ^ 2) +
               2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
               3 * ((v 1).re ^ 2 + (v 1).im ^ 2)) := by
        simp [p₁, dotProduct, mulVec, Fin.sum_univ_two, hs_def]
        ring
      rw [hval]
      apply mul_pos hr_pos
      nlinarith [sq_nonneg ((v 0).re + (v 1).re), sq_nonneg ((v 0).im + (v 1).im)]
  have hp₂ : OMA.S_mo_71551.IsHermPosDef p₂ := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p₂, Matrix.conjTranspose_apply, hs_conj]
    · intro v hv
      have hnz : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 := by
        by_contra hle
        apply hv
        ext i
        fin_cases i <;> apply Complex.ext <;> dsimp <;> nlinarith
      have hval : (star v ⬝ᵥ p₂.mulVec v).re =
          r * (2 * ((v 0).re ^ 2 + (v 0).im ^ 2) +
               2 * ((v 0).im * (v 1).re - (v 0).re * (v 1).im) +
               3 * ((v 1).re ^ 2 + (v 1).im ^ 2)) := by
        simp [p₂, dotProduct, mulVec, Fin.sum_univ_two, hs_def]
        ring
      rw [hval]
      apply mul_pos hr_pos
      nlinarith [sq_nonneg ((v 0).re - (v 1).im), sq_nonneg ((v 0).im + (v 1).re)]
  have hfac₁ : g₁ = u₁ * p₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g₁, u₁, p₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; try simp [hs_sq']; try norm_num)
  have hfac₂ : g₂ = u₂ * p₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g₂, u₂, p₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; try simp [Complex.I_sq, hs_sq']; try ring_nf; try norm_num)
  have hres := h g₁ g₂ u₁ u₂ hg₁ hg₂ hcomm ⟨hu₁, p₁, hp₁, hfac₁⟩ ⟨hu₂, p₂, hp₂, hfac₂⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) hres
  simp [u₁, u₂, Matrix.mul_apply, Fin.sum_univ_two, hs_def] at h00
  nlinarith [hr_pos]
