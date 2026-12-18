import OMAStatements.S_mo_286399
import Mathlib

/-!
Rz and Ry are rotations, so every Euler product lies in SO(3). Take f R = 1 + R₀₂² - R₁₂², which is
nonnegative on SO(3) since the second row has norm 1. The last column of the Euler product is
(cos α sin β, sin α sin β, cos β), so f ∘ euler = 1 + sin²β (cos²α - sin²α) ≥ 1 for α near 0. But the
rotations Rx θ about the first axis tend to 1 inside SO(3) and f (Rx θ) = 1 - sin²θ < 1.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  intro Rz Ry euler SO
  have memSO : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → R ∈ SO :=
    fun R h1 h2 => Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h1, h2⟩
  have hz : ∀ t, Rz t ∈ SO := by
    intro t
    apply memSO
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Rz, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have hy : ∀ t, Ry t ∈ SO := by
    intro t
    apply memSO
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Ry, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  let Rx : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
    !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]
  have hx : ∀ t, Rx t ∈ SO := by
    intro t
    apply memSO
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Rx, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have e : ∀ a : ℝ × ℝ × ℝ, euler a 0 2 = Real.cos a.1 * Real.sin a.2.1 ∧
      euler a 1 2 = Real.sin a.1 * Real.sin a.2.1 := by
    intro a
    constructor <;> simp [euler, Rz, Ry]
  have e0 : euler 0 0 2 = 0 ∧ euler 0 1 2 = 0 := by
    constructor <;> simp [euler, Rz, Ry]
  refine ⟨fun a => Submonoid.mul_mem _ (Submonoid.mul_mem _ (hz _) (hy _)) (hz _),
    fun R => 1 + R 0 2 ^ 2 - R 1 2 ^ 2, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.add ((continuous_id.matrix_elem 0 2).pow 2)).sub
      ((continuous_id.matrix_elem 1 2).pow 2)
  · intro R hR
    have ho : R * Rᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
    have h11 := congrFun (congrFun ho 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h11
    show 0 ≤ 1 + R 0 2 ^ 2 - R 1 2 ^ 2
    nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 0 2)]
  · have hc : Continuous fun a : ℝ × ℝ × ℝ => Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2 := by fun_prop
    have hev : ∀ᶠ a in nhds (0 : ℝ × ℝ × ℝ), 0 < Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2 :=
      (hc.tendsto 0).eventually_const_lt (by simp)
    refine Filter.Eventually.mono hev (fun a ha => ?_)
    show 1 + euler 0 0 2 ^ 2 - euler 0 1 2 ^ 2 ≤ 1 + euler a 0 2 ^ 2 - euler a 1 2 ^ 2
    rw [e0.1, e0.2, (e a).1, (e a).2]
    nlinarith [mul_nonneg (sq_nonneg (Real.sin a.2.1)) ha.le]
  · intro h
    have h' : ∀ᶠ R in nhdsWithin (1 : Matrix (Fin 3) (Fin 3) ℝ) SO,
        1 + (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 - (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 ^ 2
          ≤ 1 + R 0 2 ^ 2 - R 1 2 ^ 2 := h
    have hRxc : Continuous Rx := continuous_matrixOf.2 (by fun_prop)
    have h0 : Rx 0 = 1 := by
      rw [Matrix.one_fin_three]
      simp [Rx]
    have T : Filter.Tendsto Rx (nhds 0) (nhdsWithin 1 SO) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨?_, Filter.Eventually.of_forall hx⟩
      rw [← h0]
      exact hRxc.tendsto 0
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (T.eventually h')
    have hθ0 : 0 < min (ε/2) 1 := lt_min (by linarith) one_pos
    have hθ1 : min (ε/2) 1 ≤ 1 := min_le_right _ _
    have hθε : min (ε/2) 1 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have key := hball (y := min (ε/2) 1) (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ0]; exact hθε)
    have hs : 0 < Real.sin (min (ε/2) 1) :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_gt_three])
    have r1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0 ∧ (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := by
      constructor <;> simp
    have r2 : Rx (min (ε/2) 1) 0 2 = 0 ∧ Rx (min (ε/2) 1) 1 2 = -Real.sin (min (ε/2) 1) := by
      constructor <;> simp [Rx]
    rw [r1.1, r1.2, r2.1, r2.2] at key
    nlinarith [hs]
