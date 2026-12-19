import Mathlib

/-!
# Do we need the Weber function to generate ray class fields?

Source: https://mathoverflow.net/questions/313775

The last paragraph asks whether the full torsion field and the Weber-value field
are always equal, including at moduli not divisible by the CM character conductor.
We test the equality at the modulus (2) in the class number one field K = ℚ(i),
for the curve E : y² = x³ - 2x over ℚ.

This curve has j = 1728 and CM by ℤ[i], the full ring of integers of K.
The automorphism (x, y) ↦ (-x, iy) generates the order-four automorphism group,
so x² is a Weber function. The point at infinity contributes no generators.
Since (2) is principal, the torsion in question is the kernel of multiplication
by 2. The exact claim tested below is K(E[2]) = K(h(E[2])) for this E and h.
Both fields are represented as intermediate fields of ℂ over ℚ containing K.
-/

namespace OMA.S_mo_313775

open WeierstrassCurve

noncomputable section

/-- The Gaussian rational field inside ℂ. -/
def K : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I}

/-- The rational Weierstrass model y² = x³ - 2x. -/
def E : WeierstrassCurve ℚ := ⟨0, 0, 0, -2, 0⟩

/-- The same curve over ℂ. -/
def EC : WeierstrassCurve.Affine ℂ := E.baseChange ℂ

/-- The affine points of order dividing two, given by their coordinates. -/
def affineTwoTorsion (x y : ℂ) : Prop := by
  classical
  exact ∃ h : EC.Nonsingular x y,
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : EC.Point) = 0

/-- The field generated over K by both coordinates of the affine 2-torsion. -/
def torsionField : IntermediateField ℚ ℂ :=
  K ⊔ IntermediateField.adjoin ℚ
    {z | ∃ x y : ℂ, affineTwoTorsion x y ∧ (z = x ∨ z = y)}

/-- The field generated over K by the finite Weber values on 2-torsion. -/
def weberField : IntermediateField ℚ ℂ :=
  K ⊔ IntermediateField.adjoin ℚ
    {z | ∃ x y : ℂ, affineTwoTorsion x y ∧ z = x ^ 2}

theorem main : torsionField = weberField := by sorry

end

end OMA.S_mo_313775
