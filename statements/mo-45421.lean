import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Scheme

/-!
# Non-Locally-Free Quasi-Coherent Modules on Non-Scheme Ringed Spaces

We formalize an affirmative answer to MathOverflow 45421 (*quasi-coherent modules outside
algebraic geometry?*): there exists a ringed space `X` (a `SheafedSpace CommRingCat`) that
is not isomorphic to any scheme (`∀ S : Scheme, IsEmpty (X ≅ S.toSheafedSpace)`), together
with a nonzero quasi-coherent `𝒪_X`-module `M : SheafOfModules` that is not locally free.
-/

namespace OMA.S_mo_45421

open CategoryTheory

/-- The underlying sheaf of rings of a ringed space `X : SheafedSpace CommRingCat`. -/
abbrev ringCatSheaf (X : AlgebraicGeometry.SheafedSpace.{1, 0, 0} CommRingCat.{0}) :
    TopCat.Sheaf RingCat.{0} X :=
  (sheafCompose _ (forget₂ CommRingCat RingCat.{0})).obj X.sheaf

/-- There exists a ringed space `X` that is not isomorphic to any scheme, carrying a
nonzero quasi-coherent `𝒪_X`-module `M` which is not locally free. -/
theorem main :
    ∃ (X : AlgebraicGeometry.SheafedSpace.{1, 0, 0} CommRingCat.{0}),
      (∀ S : AlgebraicGeometry.Scheme.{0}, IsEmpty (X ≅ S.toSheafedSpace)) ∧
      ∃ (M : SheafOfModules.{0} (ringCatSheaf X)),
        M.IsQuasicoherent ∧ ¬ Limits.IsZero M ∧ ¬ M.IsLocallyFree := by
  sorry

end OMA.S_mo_45421
