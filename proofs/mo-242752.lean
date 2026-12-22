import OMAStatements.S_mo_242752
import Mathlib

open OMA.S_mo_242752 in
theorem OMA.solution : type_of% @OMA.S_mo_242752.main := by
  intro P _ _ _ ι _ _ A _ _
  let e : (P → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ P := (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm
  let v : ι → EuclideanSpace ℝ P := e ∘ (indicatorVector ∘ A)
  have hli : LinearIndependent ℝ v ↔ LinearIndependent ℝ (indicatorVector ∘ A) :=
    LinearMap.linearIndependent_iff (e : (P → ℝ) →ₗ[ℝ] EuclideanSpace ℝ P) (LinearEquiv.ker e)
  have hg : Matrix.gram ℝ v = (intersectionMatrix A).map (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.map_apply, intersectionMatrix, Matrix.of_apply,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, e, indicatorVector, dotProduct, Finset.sum_boole, ite_and]
  rw [← hli, ← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ), hg]
  change ((Int.castRingHom ℝ).mapMatrix (intersectionMatrix A)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  simp
