import OMAStatements.S_mo_238573
import Mathlib

namespace OMA.P_mo_238573

open OMA.S_mo_238573

private lemma phi_isometry :
    ∃ φ : primX ≃ₗ[ℤ] primF,
      (∀ x y : primX, bF (φ x).1 (φ y).1 = -bX x.1 y.1) ∧
      φ ⟨![1, -1, 0], by simp [primX, bX, h2Vec]⟩ = ⟨![1, 0, 1], by simp [primF, bF, gVec]⟩ ∧
      φ ⟨![0, 1, -1], by simp [primX, bX, h2Vec]⟩ = ⟨![0, -1, -1], by simp [primF, bF, gVec]⟩ := by
  let f : primX → primF := fun x =>
    ⟨![x.1 0, x.1 2, -x.1 1], by
      have hx : x.1 0 + x.1 1 + x.1 2 = 0 := by
        simpa [primX, bX, h2Vec] using x.2
      change 2 * x.1 2 + 2 * x.1 0 - 2 * 1 * (-x.1 1) = 0
      linarith⟩
  let g : primF → primX := fun y =>
    ⟨![y.1 0, -y.1 2, y.1 1], by
      have hy : 2 * y.1 1 + 2 * y.1 0 - 2 * 1 * y.1 2 = 0 := by
        simpa [primF, bF, gVec] using y.2
      simp only [primX, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, bX, h2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith⟩
  let φ : primX ≃ₗ[ℤ] primF :=
    { toFun := f
      invFun := g
      left_inv := fun x => by ext i; fin_cases i <;> simp [f, g]
      right_inv := fun y => by ext i; fin_cases i <;> simp [f, g]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [f] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [f] <;> ring }
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y
    have hx : x.1 0 + x.1 1 + x.1 2 = 0 := by simpa [primX, bX, h2Vec] using x.2
    have hy : y.1 0 + y.1 1 + y.1 2 = 0 := by simpa [primX, bX, h2Vec] using y.2
    change x.1 0 * y.1 2 + x.1 2 * y.1 0 - 2 * (-x.1 1) * (-y.1 1) =
      -(x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2)
    have hx1 : x.1 1 = -(x.1 0 + x.1 2) := by linarith
    have hy1 : y.1 1 = -(y.1 0 + y.1 2) := by linarith
    rw [hx1, hy1]; ring
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl

end OMA.P_mo_238573

open OMA.P_mo_238573 OMA.S_mo_238573 in
theorem OMA.solution : type_of% @OMA.S_mo_238573.main := by
  refine ⟨?_, ?_, phi_isometry, ?_, ?_, by decide⟩
  · refine ⟨by decide, by decide, fun v => ⟨v 1 + v 0 - v 2, by simp [bF, gVec]; ring⟩, by decide⟩
  · refine ⟨by simp [primX, bX, h2Vec], by simp [primX, bX, h2Vec],
      by simp [primF, bF, gVec], by simp [primF, bF, gVec],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> decide
    · ext i j; fin_cases i <;> fin_cases j <;> decide
    · unfold gramA2; exact (Matrix.det_fin_two _).trans (by decide)
    · unfold gramA2Neg; exact (Matrix.det_fin_two _).trans (by decide)
    · unfold gramU2; exact (Matrix.det_fin_three _).trans (by decide)
    · exact (Matrix.det_fin_three _).trans (by decide)
    · exact (Matrix.det_fin_three _).trans (by decide)
  · intro R _ h3
    constructor
    · have hdet : (gramA2.map (Int.castRingHom R)).det = 3 := by
        rw [show gramA2.map (Int.castRingHom R) = Matrix.of ![![(2 : R), -1], ![-1, 2]] from
          Matrix.ext fun i j => by
            fin_cases i <;> fin_cases j <;>
              (change ((gramA2 _ _ : ℤ) : R) = _; dsimp [gramA2]; norm_num)]
        exact (Matrix.det_fin_two _).trans (by norm_num)
      rw [hdet]; exact h3
    · intro v
      obtain ⟨inv3, hinv3⟩ := h3
      let c : R := (v 0 + v 1 + v 2) * (inv3⁻¹ : Rˣ)
      refine ⟨v - c • ![1, 1, 1], c, ?_, by abel⟩
      have h3c : 3 * c = v 0 + v 1 + v 2 := by
        dsimp only [c]
        calc 3 * ((v 0 + v 1 + v 2) * (inv3⁻¹ : Rˣ))
            = (v 0 + v 1 + v 2) * ((inv3 : R) * (inv3⁻¹ : Rˣ)) := by rw [← hinv3]; ring
          _ = (v 0 + v 1 + v 2) * 1 := by rw [Units.mul_inv]
          _ = v 0 + v 1 + v 2 := mul_one _
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
      have : v 0 - c + (v 1 - c) + (v 2 - c) = (v 0 + v 1 + v 2) - 3 * c := by ring
      rw [this, h3c, sub_self]
  · intro k _ h3
    refine ⟨fun x hx => ?_, fun s t u => ?_⟩
    · funext i
      have hsq : x i ^ 2 = 0 := (mul_eq_zero.mp (hx i)).resolve_left h3
      exact sq_eq_zero_iff.mp hsq
    · unfold fermatCubic
      rw [Fin.sum_univ_six]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
