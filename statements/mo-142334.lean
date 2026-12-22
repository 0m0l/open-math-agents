import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Ring.Periodic

/-!
# A closed nonexact b-metric

Source: https://mathoverflow.net/questions/142334 (Question 1)
Definitions: R. Melrose, *The Atiyah–Patodi–Singer Index Theorem*, Definition 2.8
and Exercise 2.9, https://webhomes.maths.ed.ac.uk/~v1ranick/papers/melrose.pdf#page=41
Credit: @samuelmichelich

We use the compact annulus `[0,1] × (ℝ/ℤ)`. All forms and sections are written
in the periodic coordinates `(r,t)` on its cover. The b-frame is
`(r(1-r)∂r, ∂t)`, so passing to the ordinary coordinate frame multiplies the
first component by `r(1-r)`. At either boundary, the b-normal line is the
first coordinate line, and the positive inward generator differs from the
first frame vector only by a possible sign.
-/

namespace OMA.S_mo_142334

abbrev Coordinates := ℝ × ℝ

/-- A smooth symmetric quadratic form, represented by its three coefficients. -/
structure AnnulusForm where
  normal : Coordinates → ℝ
  mixed : Coordinates → ℝ
  tangent : Coordinates → ℝ
  normal_smooth : ContDiff ℝ ⊤ normal
  mixed_smooth : ContDiff ℝ ⊤ mixed
  tangent_smooth : ContDiff ℝ ⊤ tangent
  normal_periodic : ∀ r, Function.Periodic (fun t => normal (r,t)) 1
  mixed_periodic : ∀ r, Function.Periodic (fun t => mixed (r,t)) 1
  tangent_periodic : ∀ r, Function.Periodic (fun t => tangent (r,t)) 1

def AnnulusForm.eval (g : AnnulusForm) (p v : Coordinates) : ℝ :=
  g.normal p * v.1 ^ 2 + 2 * g.mixed p * v.1 * v.2 + g.tangent p * v.2 ^ 2

def IsBMetric (g : AnnulusForm) : Prop :=
  ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ v : Coordinates, v ≠ 0 → 0 < g.eval (r,t) v

/-- The evaluation of a b-vector in ordinary tangent coordinates. -/
def anchor (r : ℝ) (v : Coordinates) : Coordinates := (r * (1 - r) * v.1, v.2)

def Horizontal (g : AnnulusForm) (r : ℝ) (V : ℝ → Coordinates) : Prop :=
  ∀ t, g.normal (r,t) * (V t).1 + g.mixed (r,t) * (V t).2 = 0

/-- Only tangential derivatives survive in the bracket at the boundary. -/
noncomputable def boundaryBracket (U V : ℝ → Coordinates) (t : ℝ) : Coordinates :=
  ((U t).2 * deriv (fun s => (V s).1) t - (V t).2 * deriv (fun s => (U s).1) t,
   (U t).2 * deriv (fun s => (V s).2) t - (V t).2 * deriv (fun s => (U s).2) t)

/-- The b-normal has unit length, and its orthogonal sections are closed under bracket. -/
def IsClosed (g : AnnulusForm) : Prop :=
  ∀ r ∈ ({0, 1} : Set ℝ), (∀ t : ℝ, g.normal (r,t) = 1) ∧
    ∀ U V : ℝ → Coordinates,
      ContDiff ℝ ⊤ U → Function.Periodic U 1 → ContDiff ℝ ⊤ V → Function.Periodic V 1 →
      Horizontal g r U → Horizontal g r V → Horizontal g r (boundaryBracket U V)

/-- The defining function is `r(1-r)u(r,t)` with `u` positive and smooth.
Its logarithmic derivative in the b-frame is the sum in parentheses.
The ordinary remainder form is pulled back by the anchor. -/
def IsExact (g : AnnulusForm) : Prop :=
  ∃ u : Coordinates → ℝ, ContDiff ℝ ⊤ u ∧
    (∀ r, Function.Periodic (fun t => u (r,t)) 1) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < u (r,t)) ∧
    ∃ h : AnnulusForm, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ v : Coordinates,
      g.eval (r,t) v =
        ((1 - 2*r) * v.1 + fderiv ℝ (fun p => Real.log (u p)) (r,t) (anchor r v)) ^ 2 +
          h.eval (r,t) (anchor r v)

theorem main : ∃ g : AnnulusForm, IsBMetric g ∧ IsClosed g ∧ ¬ IsExact g := by
  sorry

end OMA.S_mo_142334
