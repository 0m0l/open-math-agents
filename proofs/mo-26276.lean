import OMAStatements.S_mo_26276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_26276.main := by
  intro a ha5 hprod
  have ha_ne : ∀ i : Fin 4, a i ≠ 0 := by
    intro i hi
    have := ha5 i
    rw [hi] at this
    norm_num at this
  have hQ : OMA.S_mo_26276.dworkQuintic a = 0 := by
    unfold OMA.S_mo_26276.dworkQuintic
    linear_combination ha5 0 + ha5 1 + ha5 2 + ha5 3 - 5 * hprod
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun i => (a i)⁻¹)
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => if i = j then (20 : ℂ) else -5
  have hH_eq : OMA.S_mo_26276.dworkHessian a = D * M * D := by
    ext i j
    simp only [OMA.S_mo_26276.dworkHessian, Matrix.of_apply, D, M, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hi := ha_ne i
      have h5 := ha5 i
      field_simp
      linear_combination h5
    · simp only [hij, ↓reduceIte]
      have hflt : Finset.univ.filter (fun k : Fin 4 => k ≠ i ∧ k ≠ j) =
          (Finset.univ.erase i).erase j := by
        ext k
        simp [and_comm]
      rw [hflt]
      have hprod_all : (∏ k : Fin 4, a k) = 1 := by
        rw [Fin.prod_univ_four]
        exact hprod
      have hmul : a i * (a j * ∏ k ∈ (Finset.univ.erase i).erase j, a k) = 1 := by
        rw [Finset.mul_prod_erase (Finset.univ.erase i) a
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        rw [Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
        exact hprod_all
      have hi := ha_ne i
      have hj := ha_ne j
      field_simp
      linear_combination -hmul
  have hD_det : D.det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    have h0 := ha_ne 0
    have h1 := ha_ne 1
    have h2 := ha_ne 2
    have h3 := ha_ne 3
    field_simp
    rw [hprod]
  let Minv : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => if i = j then (2 / 25 : ℂ) else 1 / 25
  have hM_mul : M * Minv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, M, Minv, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hM_mul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hH_det : (OMA.S_mo_26276.dworkHessian a).det ≠ 0 := by
    rw [hH_eq, Matrix.det_mul, Matrix.det_mul, hD_det, one_mul, mul_one]
    exact hM_det_ne
  refine ⟨hQ, hH_det, ?_⟩
  let c1 : ℂ := ((Real.sqrt (5 / 2) : ℝ) : ℂ) / 2
  let c2 : ℂ := ((Real.sqrt (25 / 2) : ℝ) : ℂ) / 2
  have hc1_sq : c1 ^ 2 = 5 / 8 := by
    have hsq : ((Real.sqrt (5 / 2) : ℝ) : ℂ) ^ 2 = (5 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      push_cast
      rfl
    dsimp only [c1]
    rw [div_pow, hsq]
    norm_num
  have hc2_sq : c2 ^ 2 = 25 / 8 := by
    have hsq : ((Real.sqrt (25 / 2) : ℝ) : ℂ) ^ 2 = (25 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 25 / 2)]
      push_cast
      rfl
    dsimp only [c2]
    rw [div_pow, hsq]
    norm_num
  have hc1_ne : c1 ≠ 0 := by
    intro h
    rw [h] at hc1_sq
    norm_num at hc1_sq
  have hc2_ne : c2 ≠ 0 := by
    intro h
    rw [h] at hc2_sq
    norm_num at hc2_sq
  let H0 : Matrix (Fin 4) (Fin 4) ℂ :=
    !![c1, c1, c1, c1; c2, c2, -c2, -c2; c2, -c2, c2, -c2; c2, -c2, -c2, c2]
  let H0inv : Matrix (Fin 4) (Fin 4) ℂ :=
    !![(4 * c1)⁻¹, (4 * c2)⁻¹, (4 * c2)⁻¹, (4 * c2)⁻¹;
       (4 * c1)⁻¹, (4 * c2)⁻¹, -(4 * c2)⁻¹, -(4 * c2)⁻¹;
       (4 * c1)⁻¹, -(4 * c2)⁻¹, (4 * c2)⁻¹, -(4 * c2)⁻¹;
       (4 * c1)⁻¹, -(4 * c2)⁻¹, -(4 * c2)⁻¹, (4 * c2)⁻¹]
  have hH0_mul : H0 * H0inv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [H0, H0inv] <;>
      field_simp [hc1_ne, hc2_ne] <;> ring
  refine ⟨H0 * D, ?_, ?_⟩
  · rw [Matrix.det_mul, hD_det, mul_one, isUnit_iff_ne_zero]
    intro h0
    have hdet : H0.det * H0inv.det = 1 := by
      rw [← Matrix.det_mul, hH0_mul, Matrix.det_one]
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet
  · intro v
    rw [hH_eq]
    have hmulVec : ∀ k : Fin 4, ((H0 * D).mulVec v) k =
        ∑ j : Fin 4, H0 k j * ((a j)⁻¹ * v j) := by
      intro k
      simp only [Matrix.mulVec, dotProduct, D, Matrix.mul_diagonal, mul_assoc]
    have hDM : ∀ i j : Fin 4, (D * M * D) i j = (a i)⁻¹ * M i j * (a j)⁻¹ := by
      intro i j
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [hmulVec, hDM, Fin.sum_univ_four, M, H0, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    set w0 := (a 0)⁻¹ * v 0
    set w1 := (a 1)⁻¹ * v 1
    set w2 := (a 2)⁻¹ * v 2
    set w3 := (a 3)⁻¹ * v 3
    have hlin :
        (1 / 2 : ℂ) *
          (v 0 * ((a 0)⁻¹ * 20 * (a 0)⁻¹) * v 0 + v 0 * ((a 0)⁻¹ * -5 * (a 1)⁻¹) * v 1 +
            v 0 * ((a 0)⁻¹ * -5 * (a 2)⁻¹) * v 2 + v 0 * ((a 0)⁻¹ * -5 * (a 3)⁻¹) * v 3 +
          (v 1 * ((a 1)⁻¹ * -5 * (a 0)⁻¹) * v 0 + v 1 * ((a 1)⁻¹ * 20 * (a 1)⁻¹) * v 1 +
            v 1 * ((a 1)⁻¹ * -5 * (a 2)⁻¹) * v 2 + v 1 * ((a 1)⁻¹ * -5 * (a 3)⁻¹) * v 3) +
          (v 2 * ((a 2)⁻¹ * -5 * (a 0)⁻¹) * v 0 + v 2 * ((a 2)⁻¹ * -5 * (a 1)⁻¹) * v 1 +
            v 2 * ((a 2)⁻¹ * 20 * (a 2)⁻¹) * v 2 + v 2 * ((a 2)⁻¹ * -5 * (a 3)⁻¹) * v 3) +
          (v 3 * ((a 3)⁻¹ * -5 * (a 0)⁻¹) * v 0 + v 3 * ((a 3)⁻¹ * -5 * (a 1)⁻¹) * v 1 +
            v 3 * ((a 3)⁻¹ * -5 * (a 2)⁻¹) * v 2 + v 3 * ((a 3)⁻¹ * 20 * (a 3)⁻¹) * v 3)) =
        c1 ^ 2 * (w0 + w1 + w2 + w3) ^ 2 +
        c2 ^ 2 * (w0 + w1 - w2 - w3) ^ 2 +
        c2 ^ 2 * (w0 - w1 + w2 - w3) ^ 2 +
        c2 ^ 2 * (w0 - w1 - w2 + w3) ^ 2 := by
      rw [hc1_sq, hc2_sq]
      simp only [w0, w1, w2, w3]
      ring
    rw [hlin]
    simp only [w0, w1, w2, w3]
    ring
