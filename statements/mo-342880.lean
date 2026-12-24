import Mathlib

/-!
# Spreading out a morphism of the generic fibers

Source: https://mathoverflow.net/questions/342880 (user289143, 2019-10-01; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ and $Y$ be finite type schemes over $\mathrm{Spec} \mathbb{Z}$ and let $f_\xi : X_\xi \rightarrow Y_\xi$ be a morphism between the generic fibers. Then $f_\xi$ spreads out to a morphism $g_U : X_U \rightarrow Y_U$ over some open $U \subset \mathrm{Spec} \mathbb{Z}$. Furthermore, if $f_\xi$ also spreads out to $h: X_V \rightarrow Y_V$ over $V \subset \mathrm{Spec}\mathbb{Z}$, then $g_W = h_W$ for some non-empty open $W\subset U \cap V$.

Conventions: The base is the Mathlib scheme `Spec ℤ`. Its generic point is represented by `Spec ℚ → Spec ℤ` induced by the integer-to-rational ring map. The rings are lifted to the universe of the schemes. Finite type means locally of finite type and quasi-compact. Opens are Mathlib scheme opens with their induced open subschemes. Inclusion allows equality. Fibers and restrictions are categorical pullbacks. A morphism over a base preserves the projection to it. An extension over an open has the given generic fiber via the factorization of the generic point through that open. Agreement over the smaller open means that one morphism over it is the restriction of both extensions.

Not stated here: The steps in the author's attempted proof by affine covers and gluing.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_342880

universe u

/-- The spectrum of the integers in the universe of the schemes. -/
noncomputable def integerSpectrum : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ))

/-- The spectrum of the rationals, the spectrum of the residue field at the generic point. -/
noncomputable def rationalSpectrum : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℚ))

/-- The generic-point morphism induced by inclusion of the integers into the rationals. -/
noncomputable def genericPoint : rationalSpectrum.{u} ⟶ integerSpectrum.{u} :=
  Spec.map (CommRingCat.ofHom
    ((Int.castRingHom (ULift.{u} ℚ)).comp
      (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom))

/-- The projection between two base changes along a map of bases over the original base. -/
noncomputable def baseChangeProjection {S T T' X : Scheme.{u}} (x : X ⟶ S)
    {t : T ⟶ S} {t' : T' ⟶ S} (r : T' ⟶ T) (hr : r ≫ t = t') :
    pullback x t' ⟶ pullback x t :=
  pullback.map x t' x t (𝟙 X) r (𝟙 S)
    ((Category.comp_id x).trans (Category.id_comp x).symm)
    ((Category.comp_id t').trans hr.symm)

/-- A morphism of base changes is over the base when it commutes with the projections. -/
def IsOverBase {S T X Y : Scheme.{u}} (x : X ⟶ S) (y : Y ⟶ S) (t : T ⟶ S)
    (f : pullback x t ⟶ pullback y t) : Prop :=
  f ≫ pullback.snd y t = pullback.snd x t

/-- A morphism over the smaller base is the restriction of one over the larger base when the
comparison square induced by a map of bases over the original base commutes. -/
def IsRestriction {S T T' X Y : Scheme.{u}} (x : X ⟶ S) (y : Y ⟶ S)
    (t' : T' ⟶ S) (t : T ⟶ S) (f : pullback x t' ⟶ pullback y t')
    (g : pullback x t ⟶ pullback y t) : Prop :=
  ∃ (r : T' ⟶ T) (hr : r ≫ t = t'),
    f ≫ baseChangeProjection y r hr = baseChangeProjection x r hr ≫ g

theorem main :
    ∀ (X Y : Scheme.{u}) (x : X ⟶ integerSpectrum.{u}) (y : Y ⟶ integerSpectrum.{u})
      (_ : LocallyOfFiniteType x) (_ : QuasiCompact x)
      (_ : LocallyOfFiniteType y) (_ : QuasiCompact y)
      (f : pullback x genericPoint ⟶ pullback y genericPoint)
      (_ : IsOverBase x y genericPoint f),
      ∃ (U : integerSpectrum.{u}.Opens) (g : pullback x U.ι ⟶ pullback y U.ι),
        IsOverBase x y U.ι g ∧ IsRestriction x y genericPoint U.ι f g ∧
          ∀ (V : integerSpectrum.{u}.Opens) (h : pullback x V.ι ⟶ pullback y V.ι),
            ((IsOverBase x y V.ι h ∧ IsRestriction x y genericPoint V.ι f h) →
              ∃ (W : integerSpectrum.{u}.Opens),
                W ≠ ⊥ ∧ W ≤ U ⊓ V ∧
                  ∃ (k : pullback x W.ι ⟶ pullback y W.ι),
                    IsOverBase x y W.ι k ∧
                      IsRestriction x y W.ι U.ι k g ∧ IsRestriction x y W.ι V.ι k h) := by
  sorry

end OMA.S_mo_342880
