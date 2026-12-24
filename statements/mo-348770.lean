import Mathlib

/-!
# Smoothness of the stack of Shtukas without modifications (the unrestricted rank-one Hecke map)

Source: https://mathoverflow.net/questions/348770 (sdigr, 20 December 2019)
Credit: @sobrien032

Question (MathOverflow 348770). “My question is, whether in this situation one can still prove the etaleness of
$\mathop{\mathcal{H}\!\mathit{ecke}}^1\to X^2\times \mathop{\mathcal{B}\!\mathit{un}}^1$ and $\mathop{\mathcal{S}\!\mathit{ht}}^1\to X^2$, or what could go wrong in this case.”

Scope: narrower than the question. main states the affirmative infinitesimal uniqueness test for the unrestricted rank-one Hecke map on the two standard charts of the projective line, with legs 0 and infinity and both bundles the structure sheaf. The shtuka map is outside the scope.

`main` asks whether over the dual numbers of every finite field, any two such Hecke modifications
with equal reductions are isomorphic over the fixed legs and first line bundle. Formal
unramifiedness, and hence étaleness, requires this uniqueness up to isomorphism.

Conventions:
* Over a ring `R`, the projective line is glued from two copies of `Spec R[t]` along
  `Spec R[t,t⁻¹]` by inversion. The legs are the zero sections in the respective charts.
  Their complement is this common affine open.
* The first and second bundles in each tested object are the structure sheaf. On the complement
  an isomorphism of these bundles is multiplication by a unique unit of the Laurent polynomial
  ring. Every such unit is allowed as a modification, including units with nilpotent coefficients.
  The two chosen lifts are included in the original fiber. In fact the structure sheaf on the
  projective line has only trivial line-bundle lifts over the dual numbers: the controlling
  `H¹(𝒪)` vanishes since every Laurent polynomial is a sum of polynomials in `t` and in `t⁻¹`.
* An isomorphism over the fixed base data is an isomorphism of the second bundles which, on
  the complement, carries the first modification to the second. The first bundle map is the
  identity. The restriction of the second-bundle automorphism acts by its value on the global
  section `1`, restricted to the common open. This tests all isomorphisms between the chosen
  objects in the Hecke fiber.
* Specialization uses the coefficient map from the dual numbers to the field sending ε to zero.
  Both bundles and both sections are defined on the same two charts over each ring, so equal
  reduced units give the same reduced object. This is a test of the Hecke map at a particular
  base point for each field. The étaleness criterion is applied to the tested objects
  mathematically, without constructing the whole moduli stack in Lean. The Frobenius pullback
  and the question of smoothness are omitted.
-/

namespace OMA.S_mo_348770

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable (R : Type) [CommRing R]

/-- The first chart of the projective line. -/
noncomputable abbrev affineChart := Spec (CommRingCat.of (Polynomial R))

/-- The common open of the two charts. -/
noncomputable abbrev torus := Spec (CommRingCat.of (LaurentPolynomial R))

/-- The common open embeds in the first chart with coordinate `t`. -/
noncomputable def intoZeroChart : torus R ⟶ affineChart R :=
  Spec.map (CommRingCat.ofHom Polynomial.toLaurent)

/-- Inversion interchanges the two coordinates on the common open. -/
noncomputable def torusInversion : torus R ≅ torus R :=
  Scheme.Spec.mapIso
    (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.symm.op

/-- The common open embeds in the second chart with coordinate `t⁻¹`. -/
noncomputable def intoInfinityChart : torus R ⟶ affineChart R :=
  (torusInversion R).hom ≫ intoZeroChart R

noncomputable abbrev chartOpen : IsOpenImmersion (intoZeroChart R) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial R)

noncomputable abbrev infinityChartOpen : IsOpenImmersion (intoInfinityChart R) := by
  let inst := chartOpen R
  unfold intoInfinityChart
  infer_instance

noncomputable abbrev projectiveLinePushout :
    HasPushout (intoZeroChart R) (intoInfinityChart R) := by
  let instZero := chartOpen R
  let instInfinity := infinityChartOpen R
  infer_instance

/-- The projective line defined by its two affine charts. -/
noncomputable def projectiveLine : Scheme :=
  letI := projectiveLinePushout R
  pushout (intoZeroChart R) (intoInfinityChart R)

noncomputable def zeroChart : affineChart R ⟶ projectiveLine R :=
  letI := projectiveLinePushout R
  pushout.inl (intoZeroChart R) (intoInfinityChart R)

noncomputable def infinityChart : affineChart R ⟶ projectiveLine R :=
  letI := projectiveLinePushout R
  pushout.inr (intoZeroChart R) (intoInfinityChart R)

/-- The projection of an affine-line chart to the base. -/
noncomputable def chartProjection : affineChart R ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

/-- The projection of the glued projective line to the base. -/
noncomputable def projectiveLineProjection : projectiveLine R ⟶ Spec (CommRingCat.of R) := by
  letI := projectiveLinePushout R
  refine pushout.desc (chartProjection R) (chartProjection R) ?_
  have h : intoZeroChart R ≫ chartProjection R =
      Spec.map (CommRingCat.ofHom LaurentPolynomial.C) := by
    rw [intoZeroChart, chartProjection, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext Polynomial.toLaurent_C
  rw [intoInfinityChart, Category.assoc, h]
  change Spec.map (CommRingCat.ofHom LaurentPolynomial.C) =
    Spec.map (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom LaurentPolynomial.C)
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => (LaurentPolynomial.invert_C r).symm

/-- The zero section in an affine-line chart. -/
noncomputable def chartOrigin : Spec (CommRingCat.of R) ⟶ affineChart R :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R)))

/-- The leg at zero, given by evaluating the first coordinate at zero. -/
noncomputable def legZero : Spec (CommRingCat.of R) ⟶ projectiveLine R :=
  chartOrigin R ≫ zeroChart R

/-- The leg at infinity, given by evaluating the second coordinate at zero. -/
noncomputable def legInfinity : Spec (CommRingCat.of R) ⟶ projectiveLine R :=
  chartOrigin R ≫ infinityChart R

/-- The open inclusion of the complement of the two legs. -/
noncomputable def overlap : torus R ⟶ projectiveLine R :=
  intoZeroChart R ≫ zeroChart R

/-- Restriction of global functions to the complement of the legs. -/
noncomputable def restrictOverlap : Γ(projectiveLine R, ⊤) ⟶
    CommRingCat.of (LaurentPolynomial R) :=
  (overlap R).appTop ≫ (Scheme.ΓSpecIso _).hom

/-- The trivial line bundle on a scheme, realized as an `𝒪ₓ`-module. -/
noncomputable abbrev structureLine (X : Scheme) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The scalar of a structure-sheaf automorphism is its value on the global section one. -/
noncomputable def globalMultiplier {X : Scheme} (v : structureLine X ≅ structureLine X) :
    Γ(X, ⊤) :=
  v.hom.app ⊤ (1 : Γ(X, ⊤))

/-- A Hecke modification for these fixed legs and structure-sheaf bundles. -/
abbrev Modification := (LaurentPolynomial R)ˣ

/-- Two such modifications are isomorphic in the fiber over the fixed first bundle and legs. -/
def Isomorphic (a b : Modification R) : Prop :=
  ∃ v : structureLine (projectiveLine R) ≅ structureLine (projectiveLine R),
    restrictOverlap R (globalMultiplier v) * (a : LaurentPolynomial R) = b

/-- The dual number quotient sends ε to zero and fixes the field. -/
def dualNumberQuotient : DualNumber R →+* R :=
  (TrivSqZeroExt.fstHom R R R).toRingHom

/-- Reduction on modifications by the dual number quotient, keeping the coordinates fixed. -/
noncomputable def specialize : Modification (DualNumber R) →* Modification R :=
  Units.map (AddMonoidAlgebra.mapRingHom ℤ (dualNumberQuotient R)).toMonoidHom

/-- Infinitesimal uniqueness for the specified objects of the unrestricted rank-one Hecke fiber. -/
theorem main : ∀ (k : Type) [Field k] [Finite k],
    ∀ a b : Modification (DualNumber k),
      specialize k a = specialize k b → Isomorphic (DualNumber k) a b := by
  sorry

end OMA.S_mo_348770
