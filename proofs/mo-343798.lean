import OMAStatements.S_mo_343798
import Mathlib

-- Problem: mo-343798
-- Upstream: https://mathoverflow.net/questions/343798
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_343798
open OMA.S_mo_343798 Matrix

lemma tr (X : Matrix (Fin 4) (Fin 4) ℂ) :
    trace (J4 * X) = X 2 0 + X 3 1 - X 0 2 - X 1 3 := by
  simp [trace, Fin.sum_univ_succ, mul_apply, J4]
  ring

noncomputable def build (v : Fin 5 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, v 1, v 0, v 3; -v 1, 0, v 4, -v 0; -v 0, -v 4, 0, v 2; -v 3, v 0, -v 2, 0]

lemma mem (v : Fin 5 → ℂ) : build v ∈ stdSpace := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [build]
  · rw [tr]
    simp [build]

lemma dim : Module.finrank ℂ stdSpace = 5 := by
  let e : stdSpace ≃ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun X => ![X.val 0 2, X.val 0 1, X.val 2 3, X.val 0 3, X.val 1 2]
      invFun := fun v => ⟨build v, mem v⟩
      left_inv := by
        rintro ⟨X,h,t⟩
        rw [tr] at t
        have a (i j : Fin 4) : X j i = -X i j := congrFun (congrFun h i) j
        have b : X 1 3 = -X 0 2 := by linear_combination (a 0 2 + a 1 3 - t) / 2
        have d (i : Fin 4) : X i i = 0 := by linear_combination a i i / 2
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [build, d, a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3, b]
      right_inv := by intro v; funext i; fin_cases i <;> rfl
      map_add' := by intro x y; funext i; fin_cases i <;> rfl
      map_smul' := by intro c x; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

lemma jt : J4.transpose = -J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4]

lemma js : J4 * J4 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_succ, J4, one_apply]

lemma diagG (x y z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) : isGSp4 (gsp4Diag x y z) z := by
  unfold isGSp4
  ext i j
  simp only [gsp4Diag, diagonal_transpose, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [J4] <;> field_simp

lemma preserve (g : Matrix (Fin 4) (Fin 4) ℂ) (z : ℂ) (hg : isGSp4 g z)
    (X : Matrix (Fin 4) (Fin 4) ℂ) (h : X ∈ stdSpace) : stdAction g z X ∈ stdSpace := by
  obtain ⟨h,t⟩ := h
  unfold stdAction
  constructor
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, h,
      neg_mul, mul_neg, smul_neg, Matrix.mul_assoc]
  · rw [Matrix.mul_smul, trace_smul, ← Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.smul_mul, trace_smul, t, smul_zero, smul_zero]

lemma basis0 : stdBasisVec 0 ∈ stdSpace := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [stdBasisVec]
  · rw [tr]
    norm_num [stdBasisVec]

lemma weil0 : stdAction J4 1 (stdBasisVec 0) = stdBasisVec 0 := by
  ext i j
  simp only [stdAction, inv_one, one_smul, mul_apply, transpose_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [J4, stdBasisVec]

lemma wt0 (x y z : ℂ) (_hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0) :
    stdAction (gsp4Diag x y z) z (stdBasisVec 0) =
      stdBasisVec 0 := by
  ext i j
  simp only [stdAction, gsp4Diag, diagonal_transpose, mul_diagonal, diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [stdBasisVec] <;> field_simp

lemma basis1 : stdBasisVec 1 ∈ stdSpace := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [stdBasisVec]
  · rw [tr]
    norm_num [stdBasisVec]

lemma weil1 : stdAction J4 1 (stdBasisVec 1) = stdBasisVec 2 := by
  ext i j
  simp only [stdAction, inv_one, one_smul, mul_apply, transpose_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [J4, stdBasisVec]

lemma wt1 (x y z : ℂ) (_hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0) :
    stdAction (gsp4Diag x y z) z (stdBasisVec 1) =
      (z⁻¹ * x * y) • stdBasisVec 1 := by
  ext i j
  simp only [stdAction, gsp4Diag, diagonal_transpose, mul_diagonal, diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [stdBasisVec] <;> field_simp

lemma basis2 : stdBasisVec 2 ∈ stdSpace := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [stdBasisVec]
  · rw [tr]
    norm_num [stdBasisVec]

lemma weil2 : stdAction J4 1 (stdBasisVec 2) = stdBasisVec 1 := by
  ext i j
  simp only [stdAction, inv_one, one_smul, mul_apply, transpose_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [J4, stdBasisVec]

lemma wt2 (x y z : ℂ) (_hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0) :
    stdAction (gsp4Diag x y z) z (stdBasisVec 2) =
      (z * x⁻¹ * y⁻¹) • stdBasisVec 2 := by
  ext i j
  simp only [stdAction, gsp4Diag, diagonal_transpose, mul_diagonal, diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [stdBasisVec] <;> field_simp

lemma basis3 : stdBasisVec 3 ∈ stdSpace := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [stdBasisVec]
  · rw [tr]
    norm_num [stdBasisVec]

lemma weil3 : stdAction J4 1 (stdBasisVec 3) = stdBasisVec 4 := by
  ext i j
  simp only [stdAction, inv_one, one_smul, mul_apply, transpose_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [J4, stdBasisVec]

lemma wt3 (x y z : ℂ) (_hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0) :
    stdAction (gsp4Diag x y z) z (stdBasisVec 3) =
      (x * y⁻¹) • stdBasisVec 3 := by
  ext i j
  simp only [stdAction, gsp4Diag, diagonal_transpose, mul_diagonal, diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [stdBasisVec] <;> field_simp

lemma basis4 : stdBasisVec 4 ∈ stdSpace := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [stdBasisVec]
  · rw [tr]
    norm_num [stdBasisVec]

lemma weil4 : stdAction J4 1 (stdBasisVec 4) = stdBasisVec 3 := by
  ext i j
  simp only [stdAction, inv_one, one_smul, mul_apply, transpose_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [J4, stdBasisVec]

lemma wt4 (x y z : ℂ) (_hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0) :
    stdAction (gsp4Diag x y z) z (stdBasisVec 4) =
      (x⁻¹ * y) • stdBasisVec 4 := by
  ext i j
  simp only [stdAction, gsp4Diag, diagonal_transpose, mul_diagonal, diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [stdBasisVec] <;> field_simp

lemma nz {s : ℂ} (h : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h)
    (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

lemma diff (c : ℂ) : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℂ (s + c))⁻¹) :=
  Complex.differentiable_Gammaℂ_inv.comp ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).add_const c)

end OMA.Aux_mo_343798

open OMA.S_mo_343798 OMA.Aux_mo_343798

theorem OMA.solution : type_of% @OMA.S_mo_343798.main := by
  refine ⟨jt, js, ?_, diagG, dim, preserve, ?_, ?_, ⟨weil0, weil1, weil2, weil3, weil4⟩, ?_⟩
  · rw [isGSp4, jt, neg_mul, js, neg_neg, one_mul, one_smul]
  · intro k
    fin_cases k
    · exact basis0
    · exact basis1
    · exact basis2
    · exact basis3
    · exact basis4
  · intro x y z hx hy hz
    exact ⟨wt0 x y z hx hy hz, wt1 x y z hx hy hz, wt2 x y z hx hy hz,
      wt3 x y z hx hy hz, wt4 x y z hx hy hz⟩
  · intro a b hb ha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s
      simp only [spinLFactor, Complex.Gammaℝ_mul_Gammaℝ_add_one]
    · intro s
      simp only [stdLFactor, Complex.Gammaℝ_mul_Gammaℝ_add_one]
    · simp only [spinLFactor, mul_inv]
      exact (diff _).mul (diff _)
    · simp only [stdLFactor, mul_inv, sub_eq_add_neg, add_assoc]
      exact (Complex.differentiable_Gammaℝ_inv.mul (diff _)).mul (diff _)
    · intro s hs
      have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
      have ha' : (b : ℝ) ≤ a := by exact_mod_cast ha
      unfold spinLFactor stdLFactor
      refine ⟨mul_ne_zero (nz ?_) (nz ?_),
        mul_ne_zero (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs) (nz ?_)) (nz ?_)⟩ <;>
        norm_num [Complex.div_re] <;> linarith
