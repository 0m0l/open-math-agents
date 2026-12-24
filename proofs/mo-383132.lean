import OMAStatements.S_mo_383132
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_383132.main := by
  intro n A hA s hs h U d B
  have hU : (star (U : Matrix (Fin n) (Fin n) ℝ)) * U = 1 := Unitary.coe_star_mul_self U
  have hU' : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hB : B = U * diagonal d * star (U : Matrix (Fin n) (Fin n) ℝ) := Unitary.conjStarAlgAut_apply _ _
  have hAe : A = U * diagonal h.eigenvalues * star (U : Matrix (Fin n) (Fin n) ℝ) := by
    have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have hev : ∀ i, 0 < h.eigenvalues i := fun i => hA.eigenvalues_pos i
  have hd : ∀ i, 0 < d i := by
    intro i
    simp only [d, OMA.S_mo_383132.pooled]
    split_ifs with hi
    · apply div_pos
      · exact Finset.sum_pos (fun j _ => hev j) hs
      · exact_mod_cast hs.card_pos
    · exact hev i
  refine ⟨?_, ?_, ?_⟩
  · rw [hB]
    have hinj : Function.Injective (U : Matrix (Fin n) (Fin n) ℝ).vecMul := by
      intro v w hvw
      have := congrArg (fun x => x ᵥ* (star (U : Matrix (Fin n) (Fin n) ℝ))) hvw
      simpa [vecMul_vecMul, hU'] using this
    have := (posDef_diagonal_iff.2 hd).mul_mul_conjTranspose_same hinj
    simpa [star_eq_conjTranspose] using this
  · intro i hi j hj
    simp [d, OMA.S_mo_383132.pooled, hi, hj]
  · generalize h.eigenvalues = ev at hAe ⊢
    have hdiff : B - A = U * diagonal (fun i => d i - ev i) *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hB, hAe, ← sub_mul, ← mul_sub, diagonal_sub]
    have key : (B - A) * (B - A) = U * diagonal (fun i => (d i - ev i) ^ 2) *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hdiff]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (U : Matrix (Fin n) (Fin n) ℝ)) (U : Matrix (Fin n) (Fin n) ℝ),
        hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
      congr 3
      ext i
      ring
    rw [key, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]
