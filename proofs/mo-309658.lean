import OMAStatements.S_mo_309658
import Mathlib

namespace OMA.H2_mo_309658
open Matrix

lemma normal_form {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) (hr : M.rank = r) :
    ∃ (V U : Matrix (Fin d) (Fin d) ℝ) (e : Fin d ≃ Fin r ⊕ Fin (Fintype.card (Fin d) - r)),
      IsUnit V ∧ IsUnit U ∧
      V * M * U = (fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0
        (0 : Matrix (Fin (Fintype.card (Fin d) - r)) (Fin (Fintype.card (Fin d) - r)) ℝ)).submatrix e e := by
  subst hr
  exact exists_rank_normal_form M

lemma perm_conj {d : ℕ} {T : Type} (J : Matrix T T ℝ) (e e' : Fin d ≃ T) :
    ∃ P Q : Matrix (Fin d) (Fin d) ℝ, IsUnit P ∧ IsUnit Q ∧
      J.submatrix e' e' = P * J.submatrix e e * Q := by
  classical
  set σ : Equiv.Perm (Fin d) := e'.trans e.symm
  refine ⟨(1 : Matrix (Fin d) (Fin d) ℝ).submatrix σ id,
    (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id σ, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_permute, det_one, mul_one]
    exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom ℝ)
  · rw [Matrix.isUnit_iff_isUnit_det, det_permute', det_one, mul_one]
    exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom ℝ)
  · ext i j
    simp [Matrix.mul_apply, one_apply, σ]

end OMA.H2_mo_309658

open Matrix OMA.H2_mo_309658 in
theorem OMA.solution : type_of% @OMA.S_mo_309658.main := by
  intro d k C C' _ _
  constructor
  · rintro ⟨A, B, hC⟩
    rw [hC, rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (B⁻¹).isUnit),
      rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit)]
  · intro hr
    obtain ⟨V, U, e, hV, hU, h⟩ := normal_form C C.rank rfl
    obtain ⟨V', U', e', hV', hU', h'⟩ := normal_form C' C.rank hr.symm
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := perm_conj
      (fromBlocks (1 : Matrix (Fin C.rank) (Fin C.rank) ℝ) 0 0
        (0 : Matrix (Fin (Fintype.card (Fin d) - C.rank)) (Fin (Fintype.card (Fin d) - C.rank)) ℝ)) e e'
    rw [← h, ← h'] at hPQ
    have hV'd : IsUnit V'.det := (Matrix.isUnit_iff_isUnit_det _).mp hV'
    have hU'd : IsUnit U'.det := (Matrix.isUnit_iff_isUnit_det _).mp hU'
    have hC' : C' = (V'⁻¹ * P * V) * C * (U * Q * U'⁻¹) := by
      have : C' = V'⁻¹ * (V' * C' * U') * U'⁻¹ := by
        simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hV'd, Matrix.one_mul]
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hU'd, Matrix.mul_one]
      rw [this, hPQ]
      simp only [Matrix.mul_assoc]
    have hA : IsUnit (V'⁻¹ * P * V) :=
      ((isUnit_nonsing_inv_det V' hV'd |> (Matrix.isUnit_iff_isUnit_det _).mpr).mul hP).mul hV
    have hB : IsUnit (U * Q * U'⁻¹) :=
      (hU.mul hQ).mul ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det U' hU'd))
    refine ⟨hA.unit, hB.unit⁻¹, ?_⟩
    rw [inv_inv]
    exact hC'
