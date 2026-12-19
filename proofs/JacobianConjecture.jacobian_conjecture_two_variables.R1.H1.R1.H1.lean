import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1
import Mathlib

/-! Subtracting the constant terms and rescaling the first coordinate normalizes
the Jacobian determinant, and the affine change of coordinates can be inverted. -/

open MvPolynomial RegularFunction

private theorem regular_comp_assoc {k : Type} [CommRing k]
    (F G H : RegularFunction k (Fin 2) (Fin 2)) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  funext i
  exact (bind₁_bind₁ G F (H i)).symm

private theorem regular_comp_id {k : Type} [CommRing k]
    (F : RegularFunction k (Fin 2) (Fin 2)) :
    F.comp (RegularFunction.id k (Fin 2)) = F := by
  funext i
  exact bind₁_X_right F i

private theorem regular_id_comp {k : Type} [CommRing k]
    (F : RegularFunction k (Fin 2) (Fin 2)) :
    (RegularFunction.id k (Fin 2)).comp F = F := by
  funext i
  simp [comp, RegularFunction.id]

theorem OMA.solution :
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1.H1 := by
  intro normalized k _ _ F hF
  obtain ⟨c, hc, hdet⟩ := hF
  let a := constantCoeff (F 0)
  let b := constantCoeff (F 1)
  let A : RegularFunction k (Fin 2) (Fin 2) :=
    ![C c⁻¹ * (X 0 - C a), X 1 - C b]
  let B : RegularFunction k (Fin 2) (Fin 2) :=
    ![C c * X 0 + C a, X 1 + C b]
  have hscale : (C c⁻¹ : MvPolynomial (Fin 2) k) * C c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hscale' : (C c : MvPolynomial (Fin 2) k) * C c⁻¹ = 1 := by
    rw [mul_comm, hscale]
  have hAB : A.comp B = RegularFunction.id k (Fin 2) := by
    funext i
    fin_cases i <;>
      simp [comp, RegularFunction.id, A, B, ← mul_assoc, hscale']
  let N := F.comp A
  have hN0 : N 0 = C c⁻¹ * (F 0 - C a) := by
    simp [N, comp, A]
  have hN1 : N 1 = F 1 - C b := by
    simp [N, comp, A]
  have hconst : ∀ i, constantCoeff (N i) = 0 := by
    intro i
    fin_cases i
    · simp [hN0, a]
    · simp [hN1, b]
  have hNdet : N.Jacobian.det = 1 := by
    calc
      N.Jacobian.det = C c⁻¹ * F.Jacobian.det := by
        simp only [Matrix.det_fin_two, Jacobian, Matrix.of_apply, hN0, hN1,
          pderiv_C_mul, map_sub, pderiv_C, sub_zero]
        ring
      _ = 1 := by rw [hdet, hscale]
  obtain ⟨G, hGN, hNG⟩ := normalized N hconst hNdet
  change G.comp (F.comp A) = _ at hGN
  change (F.comp A).comp G = _ at hNG
  have hGF : G.comp F = B := by
    calc
      G.comp F = (G.comp F).comp (A.comp B) := by rw [hAB, regular_comp_id]
      _ = (G.comp (F.comp A)).comp B := by simp only [regular_comp_assoc]
      _ = B := by rw [hGN, regular_id_comp]
  refine ⟨A.comp G, ?_, ?_⟩
  · rw [regular_comp_assoc, hGF, hAB]
  · rw [← regular_comp_assoc, hNG]
