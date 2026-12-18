import Mathlib

/-!
# Endomorphisms of elliptic curves, resp formal groups

MathOverflow question by user147445
https://mathoverflow.net/questions/344163

Question 1 asks whether completing at the identity gives a bijection from the
endomorphisms of an elliptic curve over its number field to the endomorphisms
of the formal group over the coefficient ring of the fixed Weierstrass model.

The sentence fixing the model over the ring generated over the integers by its
Weierstrass coefficients is represented by `coefficientRing`. The five
coefficients have indices 1, 2, 3, 4 and 6. The curve over the number field is
the base change of the model and has nonzero discriminant.

The sentence defining the formal neighborhood of the unit section is implemented
in the chart with projective Y coordinate 1, using t = -X/Y and w = -Z/Y.
`Completion` presents this neighborhood by the unique zero-constant series
w(t) solving the Weierstrass equation. Its addition law in the parameter t is
identified by the projective addition formula on two independent formal points.
The existential presentation in `main` specifies the completion by these
coordinate properties.

Pointed natural maps on the local algebra points of the smooth projective
curve represent the endomorphisms over K. Pointed morphisms of elliptic curves
are automatically group homomorphisms. The naturality condition uses all
homomorphisms of local algebras. A morphism is determined by its value at the
generic point, and the values on the local rings of the curve ensure that
this generic map is regular everywhere.

The natural map in Question 1 is specified by its graph. The formal
endomorphism, after base change to K, must give the same image of the universal
formal point as the algebraic endomorphism. This expresses both the existence
of the map over R and the bijection requested in Question 1. Completion
preserves the endomorphism ring operations wherever this map is defined.

Not stated here: Question 2 uses the Néron model over the ring of integers
and is a separate comparison.

Control: for the model y² = x³ + 2i x over Q(i), direct arithmetic gives
discriminant 512i. Substitution of (-x, iy) negates the defining equation.
In the identity chart we compared the series through degree 11, obtaining
w(t) = t³ + 2i t⁷ - 8t¹¹ to that order and w(it) = -iw(t) to the same order.
The linear coefficient i in the transformed parameter it was compared
with the even imaginary coefficients in Z[2i].
-/

namespace OMA.S_mo_344163

open WeierstrassCurve
open scoped WeierstrassCurve.Projective

universe u

variable {R K A B : Type u} [CommRing R] [CommRing K] [CommRing A] [CommRing B]

def coefficientRing (W : WeierstrassCurve K) : Subring K :=
  Subring.closure {W.a₁, W.a₂, W.a₃, W.a₄, W.a₆}

noncomputable def LocalPoint (W : WeierstrassCurve A) :=
  {p : Projective.PointClass A //
    ∃ v : Fin 3 → A, ⟦v⟧ = p ∧ W.toProjective.Equation v ∧ ∃ i, IsUnit (v i)}

noncomputable def pointClassMap (f : A →+* B) :
    Projective.PointClass A → Projective.PointClass B :=
  Quotient.map' (fun v => f ∘ v) (by
    intro v w h
    obtain ⟨a, rfl⟩ := h
    refine ⟨Units.map (f : A →* B) a, ?_⟩
    exact (Projective.comp_smul f w a).symm)

noncomputable def pointMap (W : WeierstrassCurve A) (f : A →+* B) :
    LocalPoint W → LocalPoint (W.map f) :=
  fun p => ⟨pointClassMap f p.val, by
    obtain ⟨v, hvp, hv, i, hi⟩ := p.property
    exact ⟨f ∘ v, congrArg (pointClassMap f) hvp, hv.map f, i, hi.map f⟩⟩

noncomputable def identityPoint (W : WeierstrassCurve A) : LocalPoint W :=
  ⟨⟦![0, 1, 0]⟧, ![0, 1, 0], rfl, Projective.equation_zero, 1, by simp⟩

structure AlgebraicEnd (W : WeierstrassCurve K) where
  app : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (k : K →+* A),
    LocalPoint (W.map k) → LocalPoint (W.map k)
  natural : ∀ {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (k : K →+* A) (f : A →+* B) (p : LocalPoint (W.map k)),
    pointMap (W.map k) f (app k p) = app (f.comp k) (pointMap (W.map k) f p)
  pointed : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (k : K →+* A),
    app k (identityPoint (W.map k)) = identityPoint (W.map k)

def chartPoint (t w : A) : Fin 3 → A := ![-t, 1, -w]

noncomputable def formalSumCoordinates (W : WeierstrassCurve R) (w : PowerSeries R) :
    Fin 3 → MvPowerSeries (Fin 2) R :=
  let x := MvPowerSeries.X (R := R) (0 : Fin 2)
  let y := MvPowerSeries.X (R := R) (1 : Fin 2)
  (W.map MvPowerSeries.C).toProjective.addXYZ
    (chartPoint x (w.subst x)) (chartPoint y (w.subst y))

structure Completion (W : WeierstrassCurve R) where
  w : PowerSeries R
  w_zero : w.constantCoeff = 0
  equation : (W.map PowerSeries.C).toProjective.Equation (chartPoint PowerSeries.X w)
  law : FormalGroup R
  sum_y_ne_zero : formalSumCoordinates W w 1 ≠ 0
  addition : law.toPowerSeries * formalSumCoordinates W w 1 = -formalSumCoordinates W w 0

def FormalEnd (F : FormalGroup R) :=
  {g : PowerSeries R // g.constantCoeff = 0 ∧
    g.subst F.toPowerSeries =
      F.toPowerSeries.subst
        ![g.subst (MvPowerSeries.X (0 : Fin 2)), g.subst (MvPowerSeries.X (1 : Fin 2))]}

noncomputable def universalPoint (R : Subring K) (W : WeierstrassCurve R) (F : Completion W) :
    LocalPoint ((W.map R.subtype).map PowerSeries.C) := by
  let v := chartPoint (PowerSeries.X (R := K)) (F.w.map R.subtype)
  refine ⟨⟦v⟧, v, rfl, ?_, 1, by simp [v, chartPoint]⟩
  have h := F.equation.map (f := PowerSeries.map R.subtype)
  have hv : (PowerSeries.map R.subtype) ∘ chartPoint PowerSeries.X F.w = v := by
    funext i
    fin_cases i <;> simp [v, chartPoint, PowerSeries.map_X]
  rw [hv] at h
  simpa [WeierstrassCurve.map, PowerSeries.map_C] using h

def IsCompletion (R : Subring K) (W : WeierstrassCurve R) (F : Completion W)
    (f : AlgebraicEnd (W.map R.subtype)) (g : FormalEnd F.law) [IsLocalRing (PowerSeries K)] :
    Prop :=
  let series := g.val.map R.subtype
  (f.app PowerSeries.C (universalPoint R W F)).val =
    ⟦chartPoint series ((F.w.map R.subtype).subst series)⟧

theorem main :
    ∀ (K : Type u) [Field K] [NumberField K] (R : Subring K) (W : WeierstrassCurve R),
      coefficientRing (W.map R.subtype) = R → (W.map R.subtype).IsElliptic →
      ∃ F : Completion W, ∃ restrict : AlgebraicEnd (W.map R.subtype) → FormalEnd F.law,
        Function.Bijective restrict ∧ ∀ f, IsCompletion R W F f (restrict f) := by
  sorry

end OMA.S_mo_344163
