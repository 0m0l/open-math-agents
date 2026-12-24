import Mathlib

namespace OMA.S_mo_408935

open MvPolynomial Filter

abbrev Coord (n : ℕ) := MvPolynomial (Fin (n + 1)) ℂ

variable {n : ℕ}

-- The affine cone has dimension one more than its projectivization.
def IsVariety (I : Ideal (Coord n)) (d : ℕ) : Prop :=
  (∀ f ∈ I, ∀ k : ℕ, homogeneousComponent k f ∈ I) ∧
  I.IsPrime ∧ ringKrullDim (Coord n ⧸ I) = ↑(d + 1)

-- Smoothness is regularity of the cone away from its vertex.
def IsSmoothSurface (S : Ideal (Coord n)) : Prop :=
  IsVariety S 2 ∧ ∀ i : Fin (n + 1),
    IsRegularRing (Localization.Away (Ideal.Quotient.mk S (X i)))

noncomputable def hilbert (I : Ideal (Coord n)) (m : ℕ) : ℤ :=
  Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ m).map
    (Ideal.Quotient.mkₐ ℂ I).toLinearMap)

-- On the surface the product of the ideal sheaves cuts out the divisor C + D.
-- The eventual difference of Hilbert functions gives the intersection number.
theorem main : ∀ (n : ℕ) (S C D : Ideal (Coord n)),
    IsSmoothSurface S → IsVariety C 1 → IsVariety D 1 → S ≤ C → S ≤ D →
    ∃ z : ℤ, ∀ᶠ m in atTop,
      hilbert C m + hilbert D m - hilbert (S ⊔ C * D) m = z := by sorry

end OMA.S_mo_408935
