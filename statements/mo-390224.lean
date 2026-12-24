import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Direct summands of a pushforward in the derived category of coherent sheaves

Source: https://mathoverflow.net/questions/390224

For a Noetherian scheme `X`, let `D^b(X)` denote the bounded derived category of coherent
sheaves on `X`, canonically identified with the full subcategory `D^b_coh(O_X)` of the
derived category `D(O_X)` spanned by objects whose cohomology sheaves are coherent (that is,
quasi-coherent and locally of finite type on a Noetherian scheme) and vanish outside a bounded
range of degrees. Given a closed immersion `i : Y -> X` and an object `F` of `D^b(Y)`, is
every object `G` of `D^b(X)` which is a direct summand of the exact pushforward `i_*(F)`
isomorphic in `D^b(X)` to `i_*(F')` for some object `F'` of `D^b(Y)`?
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_390224

universe u

/-- An `O_X`-module on a Noetherian scheme `X` is coherent if it is quasi-coherent and locally
of finite type (Stacks Tag 01XZ). -/
def IsCoherentModule (X : Scheme.{u}) (M : X.Modules) : Prop :=
  SheafOfModules.IsQuasicoherent M ∧ SheafOfModules.IsFiniteType M

/-- Membership in `D^b(X) = D^b_coh(O_X)`: every cohomology sheaf is coherent and all
cohomology sheaves vanish outside some bounded interval `[a, b]` of degrees (Stacks Tag 0FDB). -/
def IsBoundedCoherent (X : Scheme.{u}) [HasDerivedCategory.{u + 1} X.Modules]
    (E : DerivedCategory X.Modules) : Prop :=
  (∀ n : ℤ, IsCoherentModule X ((DerivedCategory.homologyFunctor X.Modules n).obj E)) ∧
    ∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) →
      IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj E)

/-- The derived pushforward `i_*(F)` in `D(O_X)` of a cochain complex `F` of `O_Y`-modules
along a closed immersion `i : Y -> X` (whose module pushforward `i_*` is exact). -/
noncomputable def derivedPushforwardObj {Y X : Scheme.{u}} (i : Y ⟶ X)
    [HasDerivedCategory.{u + 1} X.Modules] (F : CochainComplex Y.Modules ℤ) :
    DerivedCategory X.Modules :=
  DerivedCategory.Q.obj
    (((Scheme.Modules.pushforward i).mapHomologicalComplex (ComplexShape.up ℤ)).obj F)

/-- `G` is a direct summand of `E` in a category `C` if there exist morphisms `s : G -> E`
and `r : E -> G` with `s >> r = id_G` (in the triangulated category `D^b(X)` this is
equivalent to the existence of `H` in `D^b(X)` with `G (+) H` isomorphic to `E`). -/
def IsDirectSummand {C : Type*} [Category* C] (G E : C) : Prop :=
  ∃ (s : G ⟶ E) (r : E ⟶ G), s ≫ r = 𝟙 G

/-- MathOverflow 390224: for every Noetherian scheme `X`, closed subscheme `i : Y -> X`, and
object `F` of `D^b(Y)`, is every object `G` of `D^b(X)` that is a direct summand of `i_*(F)`
isomorphic to `i_*(F')` for some object `F'` of `D^b(Y)`? -/
theorem main :
    ∀ (X Y : Scheme.{u}) [IsNoetherian X] (i : Y ⟶ X) [IsClosedImmersion i]
      [HasDerivedCategory.{u + 1} X.Modules] [HasDerivedCategory.{u + 1} Y.Modules]
      (F : CochainComplex Y.Modules ℤ),
      IsBoundedCoherent Y (DerivedCategory.Q.obj F) →
      ∀ (G : DerivedCategory X.Modules),
        IsBoundedCoherent X G →
        IsDirectSummand G (derivedPushforwardObj i F) →
        ∃ (F' : CochainComplex Y.Modules ℤ),
          IsBoundedCoherent Y (DerivedCategory.Q.obj F') ∧
          Nonempty (G ≅ derivedPushforwardObj i F') := by
  sorry

end OMA.S_mo_390224
