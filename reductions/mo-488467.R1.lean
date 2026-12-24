import OMAStatements.S_mo_488467

/-!
Reduction of mo-488467 (SL(2,ℝ)/{±1} ≃ SO⁺(2,1) and SL(2,ℂ)/{±1} ≃ SO⁺(3,1)).
Credit: @bigdegenenergy

H1 (special case, provable now): the real case. The center of SL(2,ℝ) is {±1} and
  SL(2,ℝ)/center ≃* SO⁺(2,1), via g ↦ (H ↦ g H gᵀ) on 2×2 real symmetric matrices
  (det = t² - x² - z²). Surjectivity: send the identity to a positive definite P of det 1,
  write P = g gᵀ, and g⁻¹Λ fixes I, acting as an SO(2) rotation on the traceless part,
  which is conjugation by a rotation matrix.
H2 (open remainder): the complex case. The center of SL(2,ℂ) is {±1} and
  SL(2,ℂ)/center ≃* SO⁺(3,1), via H ↦ g H gᴴ on 2×2 Hermitian matrices, using the polar
  decomposition of Hermitian matrices and SU(2) → SO(3) for the stabiliser.

Combination: the target is the four-fold conjunction; H1 supplies the first two
conjuncts and H2 the last two.
-/

namespace OMA.R_mo_488467_R1

/-- H1: the real case `SL(2,ℝ)/{±1} ≃* SO⁺(2,1)`, together with `center SL(2,ℝ) = {±1}`. -/
def H1 : Prop :=
  (∀ g : OMA.S_mo_488467.SL2R, g ∈ Subgroup.center OMA.S_mo_488467.SL2R ↔ g = 1 ∨ g = -1) ∧
    Nonempty ((OMA.S_mo_488467.SL2R ⧸ Subgroup.center OMA.S_mo_488467.SL2R) ≃*
      OMA.S_mo_488467.SOplus21)

/-- H2: the complex case `SL(2,ℂ)/{±1} ≃* SO⁺(3,1)`, together with `center SL(2,ℂ) = {±1}`. -/
def H2 : Prop :=
  (∀ g : OMA.S_mo_488467.SL2C, g ∈ Subgroup.center OMA.S_mo_488467.SL2C ↔ g = 1 ∨ g = -1) ∧
    Nonempty ((OMA.S_mo_488467.SL2C ⧸ Subgroup.center OMA.S_mo_488467.SL2C) ≃*
      OMA.S_mo_488467.SOplus31)

theorem main : H1 → H2 → type_of% @OMA.S_mo_488467.main := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end OMA.R_mo_488467_R1
