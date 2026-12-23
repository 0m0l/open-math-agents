import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.LocalExtr

/-!
# Ribbon concordance minimality of special alternating knots

Source: Joe Boninger and Joshua Evan Greene, Conjecture 1.3,
https://arxiv.org/html/2310.19648v3#S1
Credit: @samuelmichelich

Use oriented stereographic coordinates for the ambient three-sphere. The smooth compact
annulus has a spatial projection of dimension at most two, so a point at infinity can
be chosen away from it. The boundary equalities concern the knot images.

Section 1 identifies the special alternating knots with the alternating knots that are
positive up to mirroring, using Nakamura's theorem. We express this by an alternating
diagram with all crossing signs equal, allowing either sign.
-/

namespace OMA.S_arxiv_2310_19648

open scoped ContDiff

abbrev Space := Fin 3 → ℝ
abbrev Plane := ℝ × ℝ

noncomputable def turn : ℝ := 2 * Real.pi

def SameAngle (s t : ℝ) : Prop :=
  ∃ m : ℤ, s = t + (m : ℝ) * turn

/-- A smooth embedded circle, parametrized with period 2π. -/
structure Knot where
  param : ℝ → Space
  periodic : Function.Periodic param turn
  smooth : ContDiff ℝ ∞ param
  regular : ∀ t, deriv param t ≠ 0
  injectiveOnCircle : ∀ s t, param s = param t → SameAngle s t

def AmbientlyIsotopic (J K : Knot) : Prop :=
  ∃ F G : ℝ × Space → Space,
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      F (t, G (t, x)) = x ∧ G (t, F (t, x)) = x) ∧
    (∀ x, F (0, x) = x) ∧
    (fun x => F (1, x)) '' Set.range J.param = Set.range K.param

def projected (K : Knot) (t : ℝ) : Plane := (K.param t 0, K.param t 1)

def det (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

def DoublePoint (K : Knot) (s t : ℝ) : Prop :=
  projected K s = projected K t ∧ ¬ SameAngle s t

/-- A regular diagram has an immersed projection with only transverse double points. -/
def IsRegularDiagram (K : Knot) : Prop :=
  (∀ t, deriv (projected K) t ≠ 0) ∧
  ∀ s t, DoublePoint K s t →
    det (deriv (projected K) s) (deriv (projected K) t) ≠ 0 ∧
    ∀ u, projected K u = projected K s → SameAngle u s ∨ SameAngle u t

def AtCrossing (K : Knot) (t : ℝ) : Prop := ∃ u, DoublePoint K t u

def Overpass (K : Knot) (t : ℝ) : Prop :=
  ∃ u, DoublePoint K t u ∧ K.param u 2 < K.param t 2

/-- Successive passes can straddle an endpoint of a chosen period. -/
def IsAlternatingDiagram (K : Knot) : Prop :=
  ∀ s t, s < t → t < s + turn → AtCrossing K s → AtCrossing K t →
    (∀ u ∈ Set.Ioo s t, ¬ AtCrossing K u) → (Overpass K s ↔ ¬ Overpass K t)

/-- The sign is the sign of the planar determinant with the over-strand first. -/
def HasUniformCrossingSign (K : Knot) : Prop :=
  ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
    ∀ s t, DoublePoint K s t → K.param t 2 < K.param s 2 →
      0 < sign * det (deriv (projected K) s) (deriv (projected K) t)

def IsSpecialAlternating (K : Knot) : Prop :=
  ∃ D : Knot, AmbientlyIsotopic K D ∧ IsRegularDiagram D ∧
    IsAlternatingDiagram D ∧ HasUniformCrossingSign D

/-- The interior critical points of the height are nondegenerate and none has index two. -/
def IsRibbonHeight (height : Plane → ℝ) : Prop :=
  ∀ u : Plane, u.2 ∈ Set.Ioo (0 : ℝ) 1 → fderiv ℝ height u = 0 →
    let hessian := iteratedFDeriv ℝ 2 height u
    (∀ v : Plane, (∀ w : Plane, hessian ![v, w] = 0) → v = 0) ∧
      ¬ IsLocalMax height u

/-- In the source's ordering, J is at height zero and K is at height one. -/
def RibbonBelow (J K : Knot) : Prop :=
  ∃ A : Plane → Space × ℝ,
    ContDiff ℝ ∞ A ∧
    (∀ h, Function.Periodic (fun θ => A (θ, h)) turn) ∧
    (∀ u v : Plane, u.2 ∈ Set.Icc (0 : ℝ) 1 → v.2 ∈ Set.Icc (0 : ℝ) 1 →
      A u = A v → SameAngle u.1 v.1 ∧ u.2 = v.2) ∧
    (∀ u : Plane, u.2 ∈ Set.Icc (0 : ℝ) 1 → Function.Injective (fderiv ℝ A u)) ∧
    (∀ u : Plane, u.2 ∈ Set.Ioo (0 : ℝ) 1 → (A u).2 ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ θ, (A (θ, 0)).2 = 0 ∧ (A (θ, 1)).2 = 1) ∧
    Set.range (fun θ => (A (θ, 0)).1) = Set.range J.param ∧
    Set.range (fun θ => (A (θ, 1)).1) = Set.range K.param ∧
    (∀ θ, 0 < deriv (fun s => (A (θ, s)).2) 0 ∧
      0 < deriv (fun s => (A (θ, s)).2) 1) ∧
    IsRibbonHeight (fun u => (A u).2)

theorem main :
    ∀ J K : Knot, IsSpecialAlternating K → RibbonBelow J K → AmbientlyIsotopic J K := by
  sorry

end OMA.S_arxiv_2310_19648
