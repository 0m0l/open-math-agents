import Mathlib

/-!
# An explicit modular parametrization at level 11

Source: https://mathoverflow.net/questions/155439

We treat the small-level case `N = 11` of the question, using its option of
an algebraic model with a known expression for the modular `j`-function.
The source model is `w^2 - w = z^3 - z^2 - 10*z - 20`, with its `j`-map as in
Nadir Hajouji, *Supersingular Isogeny Graphs from Algebraic Modular Curves*,
Appendix A.1 (https://arxiv.org/abs/2303.09096). We use this published model
and `j`-formula as algebraic input.

The target is Cremona 11a2 (LMFDB 11.a1), of conductor 11, with equation
`y^2 + y = x^3 - x^2 - 7820*x - 263580` (https://www.lmfdb.org/EllipticCurve/Q/11/a/).
The exact claim is that the explicit rational functions given below define a
pullback `ℚ(E) → ℚ(X₀(11))`. This realizes
the subfield requested in the question. We also check that the denominator
of the supplied `j`-map is nonzero in the source function field.
-/

namespace OMA.S_mo_155439

open WeierstrassCurve

def model : Affine ℚ := ⟨0, -1, -1, -10, -20⟩

def target : Affine ℚ := ⟨0, -1, 1, -7820, -263580⟩

/-- The equation of an affine Weierstrass curve over the rational x-line. -/
noncomputable def equation (W : Affine ℚ) : Polynomial (RatFunc ℚ) :=
  W.polynomial.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))

instance (W : Affine ℚ) : Fact (Irreducible (equation W)) :=
  ⟨(W.monic_polynomial.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc ℚ)).mp W.irreducible_polynomial⟩

/-- The function field of the affine equation, adjoining y to the rational x-line. -/
abbrev CurveField (W : Affine ℚ) := AdjoinRoot (equation W)

noncomputable def xCoord (W : Affine ℚ) : CurveField W :=
  algebraMap (RatFunc ℚ) (CurveField W) RatFunc.X

noncomputable def yCoord (W : Affine ℚ) : CurveField W :=
  AdjoinRoot.root (equation W)

noncomputable def jNumerator (z w : CurveField model) : CurveField model :=
  (z^4 + 12*z^3 - 8*z^2*w - 114*z^2 + 40*z*w + 140*z - 32*w + 217)^3

noncomputable def jDenominator (z w : CurveField model) : CurveField model :=
  (-5*z + w + 19) * (4*z^2 - z*w - 29*z + 4*w + 51)^2

noncomputable def modularJ : CurveField model :=
  jNumerator (xCoord model) (yCoord model) / jDenominator (xCoord model) (yCoord model)

noncomputable def mapX {K : Type} [Field K] (z : K) : K :=
  z + 110/(z-5) + 121/(z-5)^2 + 1452/(z-16) + 14641/(z-16)^2

noncomputable def mapXDerivative {K : Type} [Field K] (z : K) : K :=
  1 - 110/(z-5)^2 - 242/(z-5)^3 - 1452/(z-16)^2 - 29282/(z-16)^3

noncomputable def mapY (z w : CurveField model) : CurveField model :=
  ((2*w-1) * mapXDerivative z - 1)/2

theorem main :
    jDenominator (xCoord model) (yCoord model) ≠ 0 ∧
    ∃ pullback : CurveField target →ₐ[ℚ] CurveField model,
      pullback (xCoord target) = mapX (xCoord model) ∧
      pullback (yCoord target) = mapY (xCoord model) (yCoord model) := by
  sorry

end OMA.S_mo_155439
