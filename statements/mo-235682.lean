import Mathlib

/-!
# Mahler's lattice-point asymptotic with prime coordinates

The question asks for an asymptotic count of signed prime pairs in the sublevel sets of an
irreducible integral binary form of degree at least three. Irreducibility is over the rationals,
and the form is homogeneous. Pairs are ordered, with both signs allowed independently.

The two-dimensional Lebesgue area is taken at level one. The source leaves its local factors
unspecified, so the statement asks for a positive finite limiting constant after normalization by
this area and the displayed degree-squared and logarithmic factors. Finiteness of the sublevel
counts and positivity and finiteness of the area make this ratio an ordinary real asymptotic.

Source [MathOverflow 235682](https://mathoverflow.net/questions/235682).
-/

namespace OMA.S_mo_235682

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

def unitRegion (F : MvPolynomial (Fin 2) ℤ) : Set (ℝ × ℝ) :=
  {z | |F.eval₂ (Int.castRingHom ℝ) ![z.1, z.2]| ≤ 1}

def primePairs (F : MvPolynomial (Fin 2) ℤ) (Z : ℝ) : Set (ℤ × ℤ) :=
  {z | z.1.natAbs.Prime ∧ z.2.natAbs.Prime ∧ (Int.natAbs (F.eval ![z.1, z.2]) : ℝ) ≤ Z}

theorem main :
    ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ),
      3 ≤ d → F.IsHomogeneous d → Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F) →
      (∀ Z : ℝ, (primePairs F Z).Finite) ∧
      0 < volume (unitRegion F) ∧ volume (unitRegion F) < ∞ ∧
      ∃ C : ℝ, 0 < C ∧
        Tendsto
          (fun Z : ℝ => ((primePairs F Z).ncard : ℝ) /
            ((volume (unitRegion F)).toReal * (d : ℝ) ^ 2 *
              Z ^ (2 / (d : ℝ)) / (Real.log Z) ^ 2))
          atTop (𝓝 C) := by
  sorry

end

end OMA.S_mo_235682
