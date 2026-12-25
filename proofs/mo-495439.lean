import OMAStatements.S_mo_495439

-- Credit: @bigdegenenergy

open Matrix

private def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private noncomputable def curvature :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (u 0 * v 1 - u 1 * v 0) • quarterTurn)
    (by intros; simp only [Pi.add_apply, add_mul, ← add_smul]; congr 1; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)
    (by intros; simp only [Pi.add_apply, mul_add, ← add_smul]; congr 1; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)

private theorem skewEntry {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : A ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ) (i j : Fin 2) :
    A j i = -A i j :=
  congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B i j)
    ((LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ A).mp h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495439.main) := by
  intro h
  have hskew (u v : Fin 2 → ℝ) :
      curvature u v ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [curvature, quarterTurn]
  have halt (u : Fin 2 → ℝ) : curvature u u = 0 := by
    simp [curvature, mul_comm (u 0) (u 1)]
  have hcyc (u v w : Fin 2 → ℝ) :
      (curvature u v) *ᵥ w + (curvature v w) *ᵥ u + (curvature w u) *ᵥ v = 0 := by
    ext i
    fin_cases i <;>
      simp [curvature, quarterTurn, dotProduct, Fin.sum_univ_two] <;> ring
  obtain ⟨T, hTskew, hsymm, hR⟩ := h 2 (by decide) curvature hskew halt hcyc
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have hzero (w : Fin 2 → ℝ) :
      T w e₀ 0 1 = 0 ∧ T w e₁ 0 1 = 0 := by
    have h₀ := congrFun (hsymm w e₀ e₁) 0
    have h₁ := congrFun (hsymm w e₀ e₁) 1
    simp [e₀, e₁, mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
    constructor
    · have hd := skewEntry (hTskew w e₁) 0 0
      linarith
    · have hd := skewEntry (hTskew w e₀) 1 1
      have hs := skewEntry (hTskew w e₁) 0 1
      linarith
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) (hR e₀ e₁)
  simp [curvature, quarterTurn, e₀, e₁] at he
  linarith [(hzero e₀).2, (hzero e₁).1]
