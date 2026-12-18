import Mathlib

open Filter MeasureTheory
open scoped ContDiff Interval Topology

/-!
# Normal velocities of exact area-preserving variations

Source: https://mathoverflow.net/questions/443832

The question refers to the allowable velocities as a subspace. We disprove
closure under addition using a connected two-sided free-boundary minimal
cylinder. The ambient metric in coordinates (x,y,r) is
(1-r²) dx² + dy² + dr² with |r| < 1/2. The periodic coordinate y has period 1.
The initial surface r = 0 is totally geodesic and meets x = 0 and x = 1
orthogonally. The area below is the Gram determinant for arbitrary lifted
proper coordinate variations, including tangential motion.
-/

namespace OMA.S_mo_443832

abbrev PlaneFunction := ℝ → ℝ → ℝ
abbrev Square := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

structure DifferentiableCoordinates where
  value : PlaneFunction
  dx : PlaneFunction
  dy : PlaneFunction
  continuous_value : Continuous (Function.uncurry value)
  continuous_dx : Continuous (Function.uncurry dx)
  continuous_dy : Continuous (Function.uncurry dy)
  hasDerivAt_x (x y : ℝ) : HasDerivAt (fun u ↦ value u y) (dx x y) x
  hasDerivAt_y (x y : ℝ) : HasDerivAt (value x) (dy x y) y

noncomputable def onSquare (f : PlaneFunction) (h : Continuous (Function.uncurry f)) :
    C(Square, ℝ) :=
  ⟨fun z ↦ f z.1 z.2, h.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩

noncomputable def onSquareValue (f : DifferentiableCoordinates) := onSquare f.value f.continuous_value
noncomputable def onSquareX (f : DifferentiableCoordinates) := onSquare f.dx f.continuous_dx
noncomputable def onSquareY (f : DifferentiableCoordinates) := onSquare f.dy f.continuous_dy

def coordinateSum (f g : DifferentiableCoordinates) : DifferentiableCoordinates where
  value x y := f.value x y + g.value x y
  dx x y := f.dx x y + g.dx x y
  dy x y := f.dy x y + g.dy x y
  continuous_value := f.continuous_value.add g.continuous_value
  continuous_dx := f.continuous_dx.add g.continuous_dx
  continuous_dy := f.continuous_dy.add g.continuous_dy
  hasDerivAt_x x y := (f.hasDerivAt_x x y).add (g.hasDerivAt_x x y)
  hasDerivAt_y x y := (f.hasDerivAt_y x y).add (g.hasDerivAt_y x y)

/-- The local data of a proper variation in a lifted cylinder chart. -/
structure CylinderVariation where
  X : ℝ → DifferentiableCoordinates
  Y : ℝ → DifferentiableCoordinates
  normal : ℝ → DifferentiableCoordinates
  mixedY : ℝ → PlaneFunction
  mixedY_continuous (t : ℝ) : Continuous (Function.uncurry (mixedY t))
  hasDerivAt_Yy_x (t x y : ℝ) :
    HasDerivAt (fun u ↦ (Y t).dy u y) (mixedY t x y) x
  hasDerivAt_Yx_y (t x y : ℝ) :
    HasDerivAt ((Y t).dx x) (mixedY t x y) y
  leftBoundary (t y : ℝ) : (X t).value 0 y = 0
  rightBoundary (t y : ℝ) : (X t).value 1 y = 1
  periodicX (t x : ℝ) : (X t).value x 1 = (X t).value x 0
  periodicY (t x : ℝ) : (Y t).value x 1 = (Y t).value x 0 + 1
  periodicYx (t x : ℝ) : (Y t).dx x 1 = (Y t).dx x 0
  periodicNormal (t x : ℝ) : (normal t).value x 1 = (normal t).value x 0
  initialX (x y : ℝ) : (X 0).value x y = x
  initialY (x y : ℝ) : (Y 0).value x y = y
  initialNormal (x y : ℝ) : (normal 0).value x y = 0
  smallNormal : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
    ∀ y ∈ Set.Icc (0 : ℝ) 1, |(normal t).value x y| < 1 / 2
  Xx_limit : Tendsto (fun t ↦ onSquareX (X t)) (𝓝[≠] 0) (𝓝 1)
  Xy_limit : Tendsto (fun t ↦ onSquareY (X t)) (𝓝[≠] 0) (𝓝 0)
  Yx_limit : Tendsto (fun t ↦ onSquareX (Y t)) (𝓝[≠] 0) (𝓝 0)
  Yy_limit : Tendsto (fun t ↦ onSquareY (Y t)) (𝓝[≠] 0) (𝓝 1)

noncomputable def projectedJacobian (V : CylinderVariation) (t : ℝ) : PlaneFunction :=
  fun x y ↦ (V.X t).dx x y * (V.Y t).dy x y - (V.X t).dy x y * (V.Y t).dx x y

noncomputable def gramDeterminant (V : CylinderVariation) (t : ℝ) : PlaneFunction :=
  fun x y ↦ let X := V.X t; let Y := V.Y t; let r := V.normal t
    (1 - r.value x y ^ 2) *
        ((projectedJacobian V t x y) ^ 2 + (X.dx x y * r.dy x y - X.dy x y * r.dx x y) ^ 2)
      + (Y.dx x y * r.dy x y - Y.dy x y * r.dx x y) ^ 2

noncomputable def cylinderArea (V : CylinderVariation) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..1, Real.sqrt (gramDeterminant V t x y))

/-- Normal speed in the C¹ chart on the compact initial surface. -/
def HasNormalVelocity (V : CylinderVariation) (f : DifferentiableCoordinates) : Prop :=
  Tendsto (fun t ↦ t⁻¹ • onSquareValue (V.normal t)) (𝓝[≠] 0) (𝓝 (onSquareValue f)) ∧
  Tendsto (fun t ↦ t⁻¹ • onSquareX (V.normal t)) (𝓝[≠] 0) (𝓝 (onSquareX f)) ∧
  Tendsto (fun t ↦ t⁻¹ • onSquareY (V.normal t)) (𝓝[≠] 0) (𝓝 (onSquareY f)) ∧
  Tendsto (fun t ↦ t⁻¹ • (onSquareValue (V.X t) - onSquareValue (V.X 0)))
    (𝓝[≠] 0) (𝓝 0) ∧
  Tendsto (fun t ↦ t⁻¹ • (onSquareValue (V.Y t) - onSquareValue (V.Y 0)))
    (𝓝[≠] 0) (𝓝 0)

/-- A smooth graph family gives proper embeddings when its normal coordinate
lies in the ambient strip. -/
def IsSmoothGraph (V : CylinderVariation) : Prop :=
  (∀ t x y, (V.X t).value x y = x) ∧
  (∀ t x y, (V.Y t).value x y = y) ∧
  ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (V.normal p.1).value p.2.1 p.2.2)

/-- Two smooth normal speeds are allowed, and the sum cannot arise even
from a proper variation with the indicated C¹ velocity data. -/
def AreaAdditivityCounterexample : Prop :=
  ∃ f g : DifferentiableCoordinates,
    ContDiff ℝ ∞ (Function.uncurry f.value) ∧ ContDiff ℝ ∞ (Function.uncurry g.value) ∧
    (∃ V : CylinderVariation, IsSmoothGraph V ∧ HasNormalVelocity V f ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), cylinderArea V t = cylinderArea V 0) ∧
    (∃ V : CylinderVariation, IsSmoothGraph V ∧ HasNormalVelocity V g ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), cylinderArea V t = cylinderArea V 0) ∧
    ¬ ∃ V : CylinderVariation, HasNormalVelocity V (coordinateSum f g) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), cylinderArea V t = cylinderArea V 0

theorem main : AreaAdditivityCounterexample := by
  sorry

end OMA.S_mo_443832
