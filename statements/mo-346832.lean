import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_346832

/-- Let `X` be a non-singular algebraic variety over an algebraically closed field `k`
and let `F` be a coherent sheaf on `X`. Suppose
`0 → L_n → L_{n-1} → ⋯ → L_0 → F → 0` is a finite locally free resolution of `F`.
If `Ext^i(F, L_n) = 0` for all `i ≥ n`, must there exist a morphism
`g_n : L_{n-1} → L_n` such that `g_n ∘ f_n = id_{L_n}`? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (X : Scheme.{0}) (π : X ⟶ Spec (.of k))
      [IsIntegral X] [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π] [Smooth π]
      (F : X.Modules)
      [SheafOfModules.IsQuasicoherent F] [SheafOfModules.IsFiniteType.{0, 0} F]
      (n : ℕ) (_hn : 1 ≤ n)
      (C : ChainComplex X.Modules ℕ) (ε : C.X 0 ⟶ F)
      (_hzero : ∀ j, n < j → Limits.IsZero (C.X j))
      (_hfree : ∀ j, j ≤ n → SheafOfModules.IsLocallyFree.{0, 0} (C.X j))
      (_hfin : ∀ j, j ≤ n → SheafOfModules.IsFiniteType.{0, 0} (C.X j))
      (_hexact : ∀ j, C.ExactAt (j + 1))
      (hcomp : C.d 1 0 ≫ ε = 0)
      (_haug : (ShortComplex.mk (C.d 1 0) ε hcomp).Exact)
      (_hepi : Epi ε)
      (_hext : let hExt : HasExt.{1} X.Modules := HasExt.standard X.Modules
        ∀ i, n ≤ i → Subsingleton (@Abelian.Ext X.Modules _ _ hExt F (C.X n) i)),
      ∃ g : C.X (n - 1) ⟶ C.X n, C.d n (n - 1) ≫ g = 𝟙 (C.X n) := by
  sorry

end OMA.S_mo_346832
