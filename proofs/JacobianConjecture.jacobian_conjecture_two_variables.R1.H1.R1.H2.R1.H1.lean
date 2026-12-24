import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1

/-! Oceanswave gave the reduction and its two-variable proof in #179003.
   The matrix argument below gives the Bass–Connell–Wright linear normalization
   over every commutative ring, for any finite set of coordinates. -/

open MvPolynomial RegularFunction Matrix

namespace LinearNormalization

variable {k ι : Type*} [CommRing k]

private theorem composeAssoc (F G H : RegularFunction k ι ι) :
    F.comp (G.comp H) = (F.comp G).comp H := by
  funext i
  exact bind₁_bind₁ G F (H i)

private theorem rightId (F : RegularFunction k ι ι) : F.comp (id k ι) = F := by
  funext i
  exact bind₁_X_right F i

variable [Fintype ι] [DecidableEq ι]

noncomputable def linear (A : Matrix ι ι k) : RegularFunction k ι ι :=
  (id k ι) ᵥ* (C : k →+* MvPolynomial ι k).mapMatrix A

private theorem composeLinear (F : RegularFunction k ι ι) (A : Matrix ι ι k) :
    F.comp (linear A) = F ᵥ* (C : k →+* MvPolynomial ι k).mapMatrix A := by
  funext i
  simp [RegularFunction.comp, linear, vecMul, dotProduct, RegularFunction.id, bind₁_X_right]

private theorem jacobianLinear (F : RegularFunction k ι ι) (A : Matrix ι ι k) :
    (F.comp (linear A)).Jacobian = F.Jacobian * (C : k →+* MvPolynomial ι k).mapMatrix A := by
  rw [composeLinear]
  funext i j
  simp [Jacobian, mul_apply, vecMul, dotProduct, mul_comm]

theorem normalize (F : RegularFunction k ι ι) (h0 : ∀ i, constantCoeff (F i) = 0)
    (hdet : F.Jacobian.det = 1) :
    ∃ P : RegularFunction k ι ι, (∀ i, constantCoeff (P i) = 0) ∧ P.Jacobian.det = 1 ∧
      (∀ i j, constantCoeff (P.Jacobian i j) = if i = j then 1 else 0) ∧
      ((∃ G, G.comp P = id k ι ∧ P.comp G = id k ι) →
        ∃ G, G.comp F = id k ι ∧ F.comp G = id k ι) := by
  let A := (constantCoeff : MvPolynomial ι k →+* k).mapMatrix F.Jacobian
  have ha : A.det = 1 := by rw [← RingHom.map_det, hdet, map_one]
  have unit : IsUnit A.det := ha ▸ isUnit_one
  have hinv : A⁻¹.det = 1 := by simp [Matrix.det_nonsing_inv, ha]
  have cancel : (linear A⁻¹).comp (linear A) = id k ι := by
    rw [composeLinear, linear, vecMul_vecMul, ← map_mul, A.nonsing_inv_mul unit, map_one, vecMul_one]
  refine ⟨F.comp (linear A⁻¹), ?_, ?_, ?_, ?_⟩
  · intro i
    simp [composeLinear, vecMul, dotProduct, h0]
  · rw [jacobianLinear, det_mul, ← RingHom.map_det, hinv, hdet, map_one, mul_one]
  · intro i j
    rw [jacobianLinear]
    simpa [mul_apply, A, one_apply] using congrFun (congrFun (A.mul_nonsing_inv unit) i) j
  · rintro ⟨G, hleft, hright⟩
    refine ⟨(linear A⁻¹).comp G, ?_, by rwa [composeAssoc]⟩
    have recover : (F.comp (linear A⁻¹)).comp (linear A) = F := by
      rw [← composeAssoc, cancel, rightId]
    calc
      ((linear A⁻¹).comp G).comp F =
          ((linear A⁻¹).comp G).comp ((F.comp (linear A⁻¹)).comp (linear A)) := by rw [recover]
      _ = id k ι := by
        rw [composeAssoc, ← composeAssoc (linear A⁻¹) G, hleft, rightId, cancel]

end LinearNormalization

theorem OMA.solution :
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1.H1 := by
  intro k _ F
  exact LinearNormalization.normalize F
