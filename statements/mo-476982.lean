import Mathlib

/-!
# Vanishing of all higher direct images for a non-flat morphism

Source: https://mathoverflow.net/questions/476982
Asked by Yellow Pig.

For a proper, non-flat morphism of algebraic varieties, the question asks whether
a line bundle has zero higher direct images in every degree exactly when its
restriction to each fiber has zero cohomology in every degree.

For 'algebraic varieties', use integral separated schemes of finite type
over a common field and morphisms over that field. The first
sentence requires properness and nonflatness. For 'a line bundle', the
`𝒪_X`-module is locally isomorphic to `𝒪_X`. The expression `f⁻¹(s)`
uses the scheme-theoretic fiber over the residue field at `s`, and the
restriction of the bundle is its pullback. The phrase 'all points' includes
nonclosed points. Both occurrences of `i ≥ 0` include degree zero.

Vanishing of the direct images is expressed on underlying Zariski sheaves of
abelian groups. The fiber cohomology is that of the underlying abelian sheaf
of the pulled-back module. These give the usual vanishing conditions for
sheaves of modules. See https://stacks.math.columbia.edu/tag/01F1.

Controls. For the projection from `ℙ¹ × 𝔸¹` followed by the inclusion of a
coordinate line in `𝔸²`, the direct images and the cohomology of every
nonempty fiber are both zero for `𝒪(-1)`. For `𝒪`, each side detects
nonvanishing in degree zero. Monomial counts checked the dimensions
`(0, 0)` and `(1, 0)`, respectively, on `ℙ¹`. The monomial description
is at https://stacks.math.columbia.edu/tag/01XS.

A counterexample to test is the blowup `b : X ⟶ ℙ¹ × 𝔸²` at a rational
point over the origin, with exceptional divisor `E`. Take `f` to be the
composite with projection to `𝔸²` and `L = b*𝒪(-1) ⊗ 𝒪(2E)`, where
`𝒪(-1)` comes from the projective line. The fiber over the origin is the
union of a projective line and a projective plane meeting at one point. The
bundle restricts to twists `1` and `-2` on these components. Monomial
counts checked dimensions `(2, 0)` and `(0, 0, 0)` for these twists
and `(0, 0, 0)` for twist `-1` on the plane. Over `𝔽₂`, evaluating the
four sections of `𝒪(1)` on the line at the intersection gave a kernel of
size two. On the blowup of the affine chart at the center, the monomial
counts for the summands `𝒪(d - 2)` on the plane, for `0 ≤ d ≤ 6`, gave
zero higher cohomology and the degree-zero dimensions of homogeneous
polynomials in three variables of degree `d - 2`.
-/

namespace OMA.S_mo_476982

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

def IsVariety {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) : Prop :=
  IsIntegral X ∧ IsSeparated p ∧ QuasiCompact p ∧ LocallyOfFiniteType p

def IsLineBundle {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj L ≅
      SheafOfModules.unit (↑U : Scheme).ringCatSheaf)

noncomputable def underlyingAbelianSheaf {X : Scheme.{u}} (L : X.Modules) :
    TopCat.Sheaf Ab X.toTopCat :=
  ⟨L.presheaf, L.isSheaf⟩

noncomputable def higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : X.Modules) (i : ℕ) : TopCat.Sheaf Ab Y.toTopCat :=
  let F := TopCat.Sheaf.pushforward Ab f.base
  letI : F.Additive := ⟨by intros; rfl⟩
  (F.rightDerived i).obj (underlyingAbelianSheaf L)

noncomputable def fiberCohomology {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : X.Modules) (s : Y) (i : ℕ) : Type u :=
  (underlyingAbelianSheaf ((Scheme.Modules.pullback (f.fiberι s)).obj L)).H i

theorem main :
    ∀ (K : Type u) [Field K] (X Y : Scheme.{u})
      (pX : X ⟶ Spec (CommRingCat.of K)) (pY : Y ⟶ Spec (CommRingCat.of K)),
    IsVariety pX → IsVariety pY →
    ∀ (f : X ⟶ Y), f ≫ pY = pX → IsProper f → ¬ Flat f →
    ∀ (L : X.Modules), IsLineBundle L →
    (∀ i : ℕ, IsZero (higherDirectImage f L i)) ↔
      (∀ (s : Y) (i : ℕ), Subsingleton (fiberCohomology f L s i)) := by
  sorry

end OMA.S_mo_476982
