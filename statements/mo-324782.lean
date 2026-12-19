import Mathlib

/-!
# Deformation of the Hochschild–Kostant–Rosenberg isomorphism

Source: https://mathoverflow.net/questions/324782

The question asks whether the stated composite of inverse PBW symmetrization and HKR
can be made into a chain map by changing the differential on forms.
For the rational Lie algebra of three by three matrices, even the square in degrees
two and one cannot commute for any linear map from two-forms to one-forms.

The input PBW map is taken in the symmetrization direction and characterized on pure
powers, which determine it by polarization. The two HKR maps and the degree-two
Hochschild boundary are evaluated on elementary tensors. Compatibility on all such
tensors is equivalent to compatibility on chains by linearity.
The source comments discuss formality with changed comparison maps. The obstruction
here concerns retaining the exact map in the question.
-/

namespace OMA.S_mo_324782
noncomputable section

abbrev G := Matrix (Fin 3) (Fin 3) ℚ
instance : LieRing G := LieRing.ofAssociativeRing
instance : LieAlgebra ℚ G := LieAlgebra.ofAssociativeAlgebra
abbrev U := UniversalEnvelopingAlgebra ℚ G
abbrev S := SymmetricAlgebra ℚ G
abbrev OneForms := Ω[S⁄ℚ]
abbrev TwoForms := ⋀[S]^2 OneForms

def Symmetrizes (sym : S ≃ₗ[ℚ] U) : Prop :=
  ∀ (x : G) (n : ℕ),
    sym ((SymmetricAlgebra.ι ℚ G x) ^ n) = (UniversalEnvelopingAlgebra.ι ℚ x) ^ n

noncomputable def hkrOne (sym : S ≃ₗ[ℚ] U) (a b : U) : OneForms :=
  sym.symm a • KaehlerDifferential.D ℚ S (sym.symm b)

noncomputable def hkrTwo (sym : S ≃ₗ[ℚ] U) (a b c : U) : TwoForms :=
  (1 / 2 : ℚ) • (sym.symm a • (exteriorPower.ιMulti S 2)
    ![KaehlerDifferential.D ℚ S (sym.symm b), KaehlerDifferential.D ℚ S (sym.symm c)])

theorem main :
    ∀ sym : S ≃ₗ[ℚ] U, Symmetrizes sym →
      ¬ ∃ d : TwoForms →ₗ[ℚ] OneForms, ∀ a b c : U,
        d (hkrTwo sym a b c) =
          hkrOne sym (a * b) c - hkrOne sym a (b * c) + hkrOne sym (c * a) b := by
  sorry

end

end OMA.S_mo_324782
