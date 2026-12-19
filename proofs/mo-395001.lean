import OMAStatements.S_mo_395001

-- Crux: let S be the invertible complex matrix with rows (0, 1) and (1, 0).
-- For every k : ℕ with Even k, and every f : GL2 → ℂ with f ∈ matCoeffs k,
-- f 1 = f S.

open OMA.S_mo_395001 Polynomial

private noncomputable def swapMatrix : GL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by
    norm_num [Matrix.det_fin_two_of])

private theorem swap_entries :
    ent swapMatrix 0 0 = 0 ∧ ent swapMatrix 0 1 = 1 ∧
    ent swapMatrix 1 0 = 1 ∧ ent swapMatrix 1 1 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem swap_detInv : detInv swapMatrix = -1 := by
  change (Matrix.det !![(0 : ℂ), 1; 1, 0])⁻¹ = -1
  norm_num [Matrix.det_fin_two_of]

private theorem one_detInv : detInv (1 : GL2) = 1 := by
  change (Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = 1
  simp

private theorem coeff_swap (k : ℕ) (hk : Even k) (f : GL2 → ℂ)
    (hf : f ∈ matCoeffs k) : f 1 = f swapMatrix := by
  obtain ⟨i, rfl⟩ := hf
  obtain ⟨h00, h01, h10, h11⟩ := swap_entries
  have signs : (-1 : ℂ) ^ k = 1 := by
    obtain ⟨m, rfl⟩ := hk
    rw [← two_mul, pow_mul]
    norm_num
  simp only [h00, h01, h10, h11, swap_detInv, signs, one_detInv]
  simp [ent, Matrix.one_apply]

private noncomputable def witness (g : GL2) : ℂ :=
  ent g 0 0 * ent g 1 1 * detInv g

private theorem witness_mem : witness ∈ polyFunctions := by
  exact (polyFunctions.mul_mem
    (polyFunctions.mul_mem
      (Algebra.subset_adjoin (Or.inl ⟨0, 0, rfl⟩))
      (Algebra.subset_adjoin (Or.inl ⟨1, 1, rfl⟩)))
    (Algebra.subset_adjoin (Or.inr rfl)))

private theorem witness_invariant (g t : GL2) (h01 : ent t 0 1 = 0)
    (h10 : ent t 1 0 = 0) : witness (g * t) = witness g := by
  have h00 : ent (g * t) 0 0 = ent g 0 0 * ent t 0 0 := by
    change ((g : Matrix (Fin 2) (Fin 2) ℂ) * (t : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ent g 0 0 * ent t 0 0 + ent g 0 1 * ent t 1 0 = _
    simp [h10]
  have h11 : ent (g * t) 1 1 = ent g 1 1 * ent t 1 1 := by
    change ((g : Matrix (Fin 2) (Fin 2) ℂ) * (t : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ent g 1 0 * ent t 0 1 + ent g 1 1 * ent t 1 1 = _
    simp [h01]
  have hdet : Matrix.det (t : Matrix (Fin 2) (Fin 2) ℂ) = ent t 0 0 * ent t 1 1 := by
    rw [Matrix.det_fin_two]
    change ent t 0 0 * ent t 1 1 - ent t 0 1 * ent t 1 0 = _
    simp [h01]
  have hne : ent t 0 0 * ent t 1 1 ≠ 0 := by
    rw [← hdet]
    exact (Matrix.GeneralLinearGroup.det t).ne_zero
  have hmul : detInv (g * t) = detInv g * (ent t 0 0 * ent t 1 1)⁻¹ := by
    change (Matrix.det ((g : Matrix (Fin 2) (Fin 2) ℂ) * (t : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹ = _
    rw [Matrix.det_mul, hdet, mul_inv_rev]
    exact mul_comm _ _
  rw [witness, h00, h11, hmul, witness]
  calc
    _ = ent g 0 0 * ent g 1 1 * detInv g *
        ((ent t 0 0 * ent t 1 1) * (ent t 0 0 * ent t 1 1)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hne, mul_one]

private theorem adjoin_swap (k : ℕ) (hk : Even k) (f : GL2 → ℂ)
    (hf : f ∈ Algebra.adjoin ℂ (matCoeffs k)) : f 1 = f swapMatrix := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact coeff_swap k hk f hf
  | algebraMap r => rfl
  | add f g _ _ hf hg =>
      change f 1 + g 1 = f swapMatrix + g swapMatrix
      rw [hf, hg]
  | mul f g _ _ hf hg =>
      change f 1 * g 1 = f swapMatrix * g swapMatrix
      rw [hf, hg]

theorem OMA.solution : type_of% @OMA.S_mo_395001.main := by
  intro k hk _
  refine ⟨witness, witness_mem, witness_invariant, ?_⟩
  intro hw
  have heq := adjoin_swap k hk witness hw
  obtain ⟨h00, _, _, h11⟩ := swap_entries
  have hone : witness 1 = 1 := by
    simp [witness, one_detInv, ent, Matrix.one_apply]
  have hswap : witness swapMatrix = 0 := by
    simp [witness, h00, h11]
  rw [hone, hswap] at heq
  exact one_ne_zero heq
