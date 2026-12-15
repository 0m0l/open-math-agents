import Mathlib

/-!
# Simple Lie algebras from 2-step nilpotent Lie algebras

Source: https://mathoverflow.net/questions/514746 (CC BY-SA 4.0).

Question: For every finite-dimensional simple complex Lie algebra $\mathfrak{g}$,
is there some 2-step nilpotent complex Lie algebra $\mathfrak{h}$ such that
$\mathfrak{g}$ is isomorphic to a Levi subalgebra of $\mathrm{Der}_{\mathbb{C}}(\mathfrak{h})$?

Here $\mathfrak{h}$ is 2-step nilpotent if its lower central series satisfies
`LieModule.lowerCentralSeries ℂ h h 2 = ⊥` and `LieModule.lowerCentralSeries ℂ h h 1 ≠ ⊥`,
and a Levi subalgebra of `D := LieDerivation ℂ h h` is a Lie subalgebra `L : LieSubalgebra ℂ D`
complementary as a complex vector space to the solvable radical `LieAlgebra.radical ℂ D`.
We formalize the affirmative answer in `OMA.S_mo_514746.main`.
-/

namespace OMA.S_mo_514746

/-- Every finite-dimensional simple complex Lie algebra is isomorphic to a Levi subalgebra
of the derivation Lie algebra of some finite-dimensional 2-step nilpotent complex Lie algebra. -/
theorem main :
    ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
      [LieAlgebra.IsSimple ℂ g],
      ∃ (h : Type) (_ : LieRing h) (_ : LieAlgebra ℂ h),
        FiniteDimensional ℂ h ∧
        LieModule.lowerCentralSeries ℂ h h 2 = ⊥ ∧
        LieModule.lowerCentralSeries ℂ h h 1 ≠ ⊥ ∧
        ∃ L : LieSubalgebra ℂ (LieDerivation ℂ h h),
          IsCompl (L : Submodule ℂ (LieDerivation ℂ h h))
            (LieAlgebra.radical ℂ (LieDerivation ℂ h h) : Submodule ℂ (LieDerivation ℂ h h)) ∧
          Nonempty (g ≃ₗ⁅ℂ⁆ L) := by
  sorry

end OMA.S_mo_514746
