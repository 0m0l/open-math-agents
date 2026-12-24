import Mathlib

/-!
# Subadditivity after contracting analytic multiplier ideals to algebraic functions

Source: https://mathoverflow.net/questions/82080

The unrestricted inclusion in the question fails on affine three-space.
The point is \((x,y,z)=(0,0,1)\). We order the complex analytic coordinates
as \((y,(x,z))\). The algebraic stalk is the localization at the kernel of
evaluation at this point. Membership in the contraction is local finiteness
of the integral of \(|f|^2 e^{-2u}\) for the corresponding rational
function germ. The two factors in the product are the exact contractions.

For plurisubharmonicity we use upper semicontinuity and the local submean
inequality on affine complex lines. The extended circle average is the
infimum of the real averages of the lower truncations.
-/

open Filter MeasureTheory Polynomial
open scoped ENNReal Topology

namespace OMA.S_mo_82080

noncomputable section

abbrev Ambient := ℂ × (ℂ × ℂ)
abbrev YPolynomials := Polynomial ℂ
abbrev YZPolynomials := Polynomial YPolynomials
abbrev Coordinates := Polynomial YZPolynomials

instance coordinatesCommRing : CommRing Coordinates :=
  @Polynomial.commRing YZPolynomials
    (@Polynomial.commRing YPolynomials (@Polynomial.commRing ℂ inferInstance))

def center : Ambient := (0, (0, 1))

def evalYZ (y z : ℂ) : YZPolynomials →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom y) z

def evalCoordinates (q : Ambient) : Coordinates →+* ℂ :=
  Polynomial.eval₂RingHom (evalYZ q.1 q.2.2) q.2.1

def pointIdeal : Ideal Coordinates := RingHom.ker (evalCoordinates center)

instance pointIdeal_isPrime : pointIdeal.IsPrime :=
  RingHom.ker_isPrime (evalCoordinates center)

abbrev AlgLocal := Localization.AtPrime pointIdeal

def extendedCircleAverage (u : ℂ → EReal) (c : ℂ) (r : ℝ) : EReal :=
  ⨅ n : ℕ, ((Real.circleAverage (fun z => (max (u z) ((-(n : ℝ)) : EReal)).toReal) c r : ℝ) : EReal)

def LocallySubmean (u : ℂ → EReal) : Prop :=
  ∀ c, ∃ δ > 0, ∀ r, 0 < r → r < δ → u c ≤ extendedCircleAverage u c r

def Plurisubharmonic (u : Ambient → EReal) : Prop :=
  UpperSemicontinuous u ∧ (∀ x, u x ≠ ⊤) ∧
    ∀ p v : Ambient, LocallySubmean (fun z : ℂ => u (p + z • v))

def weightDensity (u : Ambient → EReal) (F : Ambient → ℂ) (q : Ambient) : ℝ≥0∞ :=
  ENNReal.ofReal (‖F q‖ ^ 2) * (EReal.exp (2 * u q))⁻¹

def multiplierIntegrable (u : Ambient → EReal) (F : Ambient → ℂ) : Prop :=
  ∃ s ∈ nhds center, (∫⁻ q in s, weightDensity u F q) ≠ ⊤

def contractedByFractions (u : Ambient → EReal) : Set AlgLocal :=
  {a | ∃ (p : Coordinates) (d : pointIdeal.primeCompl),
    a = IsLocalization.mk' AlgLocal p d ∧
      multiplierIntegrable u (fun q => evalCoordinates q p / evalCoordinates q d)}

theorem main :
    ∃ (u v : Ambient → EReal) (I J : Ideal AlgLocal),
      Plurisubharmonic u ∧ Plurisubharmonic v ∧
      contractedByFractions u = (I : Set AlgLocal) ∧
      contractedByFractions v = (J : Set AlgLocal) ∧
      ∃ a ∈ contractedByFractions (fun q => u q + v q), a ∉ I * J := by
  sorry

end

end OMA.S_mo_82080
