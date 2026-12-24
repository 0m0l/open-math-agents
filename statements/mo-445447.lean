import Mathlib

/-!
# Pushforwards of curves through different exceptional components

Source: https://mathoverflow.net/questions/445447
Credit: @pankajarm

Question. Let `(X, x)` be an isolated Gorenstein singularity of dimension at least two and let
`f : Y → X` be a resolution of singularities. Let `E₁ ≠ E₂` be irreducible components of the
exceptional divisor and let `C, D ⊆ Y` be smooth curves such that `C` meets `E₁` in exactly one
point and no other exceptional component, and `D` meets `E₂` in exactly one point and no other
exceptional component. Can `f_*𝒪_C` and `f_*𝒪_D` be the same object of `Dᵇ(X)`?

Answer formalized here: no. In every such configuration the two direct images are
non-isomorphic objects of the bounded derived category.

Reading choices:
* `X` is an integral separated scheme of finite type over a field `k` (`toBase` is the structure
  morphism, quasi-compactness of `X` plus local finite type gives finite type). The point `x` is
  closed; its local ring is Noetherian, of Krull dimension at least two, not regular, and of finite
  injective dimension over itself (Gorenstein). Every other point has a regular local ring, so the
  singularity is isolated.
* A resolution is a proper morphism `f : Y → X` from an integral scheme `Y`, smooth over `k`, which
  is an isomorphism over the open set `X ∖ {x}`.
* The exceptional divisor is the fiber `f⁻¹(x)`, as a subspace of `Y`; its irreducible components
  are taken as subsets of `Y`. As the question speaks of a divisor, each such component is assumed
  to be a prime divisor: the closure of a point of codimension one in `Y` (coheight one in the
  specialization order).
* A smooth curve in `Y` is a closed immersion `C → Y` such that `C` is smooth over `k` and every
  irreducible component of `C` has dimension one. Meeting a component in exactly one point and
  avoiding the others is read set-theoretically on underlying spaces.
* `f_*𝒪_C` is the direct image of the structure sheaf of `C` along `C → Y → X`, a sheaf of
  `𝒪_X`-modules, placed in degree zero of the bounded derived category of `𝒪_X`-modules. Under the
  hypotheses `C → X` is proper and quasi-finite, hence finite, so this is also the derived direct
  image. For such degree-zero objects, being isomorphic in the derived category of all
  `𝒪_X`-modules is the same as being isomorphic as sheaves, so nothing changes in the coherent
  derived category.
-/

namespace OMA.S_mo_445447

open AlgebraicGeometry CategoryTheory Set TopologicalSpace

universe u

/-- The exceptional locus `f⁻¹(x)` of `f` over the point `x`, as a subset of `Y`. -/
def excLocus {X Y : Scheme.{u}} (f : Y ⟶ X) (x : X) : Set Y :=
  f ⁻¹' {x}

/-- `E ⊆ Y` is the underlying set of an irreducible component of the exceptional locus. -/
def IsExcComponent {X Y : Scheme.{u}} (f : Y ⟶ X) (x : X) (E : Set Y) : Prop :=
  ∃ Z ∈ irreducibleComponents (excLocus f x), ((↑) : excLocus f x → Y) '' Z = E

/-- The local ring `𝒪_{X,x}` is Gorenstein: Noetherian and of finite injective dimension as a
module over itself. -/
def IsGorensteinPoint (X : Scheme.{u}) (x : X) : Prop :=
  IsNoetherianRing (X.presheaf.stalk x) ∧
    ∃ n : ℕ, HasInjectiveDimensionLE
      (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) n

/-- The curve `i : C → Y` meets the exceptional component `E` in exactly one point and is
disjoint from every other exceptional component of `f` over `x`. -/
def MeetsOnlyAt {X Y C : Scheme.{u}} (f : Y ⟶ X) (x : X) (i : C ⟶ Y) (E : Set Y) : Prop :=
  (∃ p : Y, range i ∩ E = {p}) ∧
    ∀ F : Set Y, IsExcComponent f x F → F ≠ E → Disjoint (range i) F

/-- The direct image `g_*𝒪_C` of the structure sheaf along `g : C → X`. -/
noncomputable def directImageOfCurve {X C : Scheme.{u}} (g : C ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward g).obj (SheafOfModules.unit C.ringCatSheaf)

noncomputable local instance (X : Scheme.{u}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard _

/-- A sheaf of `𝒪_X`-modules as an object of `Dᵇ(X)`, concentrated in degree zero. -/
noncomputable def toDb {X : Scheme.{u}} (M : X.Modules) : DerivedCategory.Bounded X.Modules :=
  ⟨(DerivedCategory.singleFunctor X.Modules 0).obj M,
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

/-- An isolated Gorenstein singularity of dimension at least two, a resolution of it, two distinct
exceptional components and two smooth curves, each meeting exactly one of them in one point. -/
structure CurvePairSetup where
  k : Type u
  [instField : Field k]
  X : Scheme.{u}
  toBase : X ⟶ Spec (CommRingCat.of k)
  X_integral : IsIntegral X
  X_locFinType : LocallyOfFiniteType toBase
  X_quasiCompact : CompactSpace X
  X_separated : IsSeparated toBase
  x : X
  x_closed : IsClosed ({x} : Set X)
  x_dim : 2 ≤ ringKrullDim (X.presheaf.stalk x)
  x_gorenstein : IsGorensteinPoint X x
  x_singular : ¬ IsRegularLocalRing (X.presheaf.stalk x)
  regular_elsewhere : ∀ z : X, z ≠ x → IsRegularLocalRing (X.presheaf.stalk z)
  Y : Scheme.{u}
  f : Y ⟶ X
  Y_integral : IsIntegral Y
  Y_smooth : Smooth (f ≫ toBase)
  f_proper : IsProper f
  f_iso_off : IsIso (f ∣_ (⟨{x}ᶜ, x_closed.isOpen_compl⟩ : X.Opens))
  exc_divisorial : ∀ E : Set Y, IsExcComponent f x E →
    ∃ η : Y, closure ({η} : Set Y) = E ∧ Order.coheight η = 1
  E₁ : Set Y
  E₂ : Set Y
  E₁_comp : IsExcComponent f x E₁
  E₂_comp : IsExcComponent f x E₂
  E_ne : E₁ ≠ E₂
  C : Scheme.{u}
  iC : C ⟶ Y
  iC_closed : IsClosedImmersion iC
  C_smooth : Smooth (iC ≫ f ≫ toBase)
  C_curve : ∀ Z ∈ irreducibleComponents C, topologicalKrullDim Z = 1
  C_meets : MeetsOnlyAt f x iC E₁
  D : Scheme.{u}
  iD : D ⟶ Y
  iD_closed : IsClosedImmersion iD
  D_smooth : Smooth (iD ≫ f ≫ toBase)
  D_curve : ∀ Z ∈ irreducibleComponents D, topologicalKrullDim Z = 1
  D_meets : MeetsOnlyAt f x iD E₂

/-- The answer: `f_*𝒪_C` and `f_*𝒪_D` are never isomorphic in `Dᵇ(X)`. -/
theorem main : ∀ S : CurvePairSetup.{u},
    IsEmpty (toDb (directImageOfCurve (S.iC ≫ S.f)) ≅
      toDb (directImageOfCurve (S.iD ≫ S.f))) := by
  sorry

end OMA.S_mo_445447
