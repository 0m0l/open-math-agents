import OMAStatements.S_mo_228809
import Mathlib

-- Problem: mo-228809
-- Upstream: https://mathoverflow.net/questions/228809
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_228809.main := by
  intro F E _ _ _ _ fk φk lam C₁ C₂ h₁ h₂ hl
  let t (x : F) (y : E) (k : ℕ) := lam k * fk k x * φk k y
  have bound (x : F) (y : E) (k : ℕ) :
      ‖t x y k‖ ≤ |lam k| * (C₁ * ‖x‖) * (C₂ * ‖y‖) := by
    have hx := ((fk k).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h₁ k) (norm_nonneg x))
    have hy := ((φk k).le_opNorm y).trans (mul_le_mul_of_nonneg_right (h₂ k) (norm_nonneg y))
    unfold t
    rw [norm_mul, norm_mul, Real.norm_eq_abs (lam k)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans hx))
  have hs (x : F) (y : E) : Summable (t x y) :=
    Summable.of_norm_bounded ((hl.mul_right _).mul_right _) (bound x y)
  let B : F →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => ∑' k, t x y k)
    (by
      intro x z y
      rw [← (hs x y).tsum_add (hs z y)]
      simp only [t, map_add, mul_add, add_mul])
    (by
      intro c x y
      rw [smul_eq_mul, ← tsum_mul_left]
      apply tsum_congr
      intro k
      simp only [t, map_smul, smul_eq_mul]
      ring)
    (by
      intro x y z
      rw [← (hs x y).tsum_add (hs x z)]
      simp only [t, map_add, mul_add])
    (by
      intro c x y
      rw [smul_eq_mul, ← tsum_mul_left]
      apply tsum_congr
      intro k
      simp only [t, map_smul, smul_eq_mul]
      ring)
  refine ⟨TensorProduct.lift B, fun x y => ⟨hs x y, ?_⟩, ?_⟩
  · rw [TensorProduct.lift.tmul]
    rfl
  intro n f φ
  rw [map_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [TensorProduct.lift.tmul, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hs (f i) (φ i)).norm).trans ?_
  refine ((hs (f i) (φ i)).norm.tsum_le_tsum (bound (f i) (φ i))
    ((hl.mul_right _).mul_right _)).trans_eq ?_
  rw [tsum_mul_right, tsum_mul_right]
  ring
