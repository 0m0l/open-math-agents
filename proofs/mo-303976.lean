import OMAStatements.S_mo_303976
import Mathlib

/-!
Counterexample with n = 2, K = ℝ, E = F = ℂ, where ℂ is sent to the matrices a + b J and
a + b J' with J = [[0,-1],[1,0]] and J' = [[0,-2],[1/2,0]]. A unit commuting with J (or with J')
has positive determinant, so the join of the two centralisers lies in GL⁺. The two images only
meet in the scalars, whose centraliser contains diag(1,-1), of determinant -1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303976.main) := by
  intro h
  have hJ : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hJ' : (!![0, -2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -2; 1 / 2, 0] = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have key := h 2 ℝ ℂ ℂ (Complex.liftAux _ hJ) (Complex.liftAux _ hJ')
  have hle : OMA.S_mo_303976.aut (Set.range (Complex.liftAux _ hJ)) ⊔
      OMA.S_mo_303976.aut (Set.range (Complex.liftAux _ hJ')) ≤ Matrix.GLPos (Fin 2) ℝ := by
    refine sup_le (fun g hg => ?_) (fun g hg => ?_)
    · have hg' : ∀ x ∈ Set.range (Complex.liftAux _ hJ),
          Commute (g : Matrix (Fin 2) (Fin 2) ℝ) x := hg
      have hc := (hg' _ ⟨Complex.I, rfl⟩).eq
      rw [Complex.liftAux_apply_I] at hc
      have h1 := congrFun (congrFun hc 0) 0
      have h2 := congrFun (congrFun hc 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
      have hd : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
      rw [Matrix.mem_glpos]
      show 0 < Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)
      have ha : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
        linarith
      have hb : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
        linarith
      rw [Matrix.det_fin_two, ha, hb] at hd ⊢
      refine lt_of_le_of_ne ?_ (Ne.symm hd)
      nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
    · have hg' : ∀ x ∈ Set.range (Complex.liftAux _ hJ'),
          Commute (g : Matrix (Fin 2) (Fin 2) ℝ) x := hg
      have hc := (hg' _ ⟨Complex.I, rfl⟩).eq
      rw [Complex.liftAux_apply_I] at hc
      have h1 := congrFun (congrFun hc 0) 0
      have h2 := congrFun (congrFun hc 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
      have hd : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
      rw [Matrix.mem_glpos]
      show 0 < Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)
      have ha : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
        linarith
      have hb : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -4 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
        linarith
      rw [Matrix.det_fin_two, ha, hb] at hd ⊢
      refine lt_of_le_of_ne ?_ (Ne.symm hd)
      nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
  have hD : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], hD, hD⟩
  have hu : u ∈ OMA.S_mo_303976.aut
      (Set.range (Complex.liftAux _ hJ) ∩ Set.range (Complex.liftAux _ hJ')) := by
    intro x hx
    obtain ⟨⟨z, rfl⟩, w, hw⟩ := hx
    have h1 := congrFun (congrFun hw 0) 1
    have h2 := congrFun (congrFun hw 1) 0
    simp [Matrix.algebraMap_matrix_apply] at h1 h2
    have hz : z.im = 0 := by linarith
    rw [Complex.liftAux_apply, hz, zero_smul, add_zero]
    exact (Algebra.commute_algebraMap_left _ _).symm
  rw [← key] at hu
  have hpos := hle hu
  rw [Matrix.mem_glpos] at hpos
  have hdet : Matrix.det (u : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    simp [u, Matrix.det_fin_two]
  change 0 < Matrix.det (u : Matrix (Fin 2) (Fin 2) ℝ) at hpos
  linarith
