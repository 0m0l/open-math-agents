import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Bounded and Lipschitz representatives depend on the metric

Source: geometricK, https://mathoverflow.net/questions/388826 (CC BY-SA).
Credit: @NotAnonymous33

Answer to the question about conditions on c: no criterion on the
group and class alone can decide either property. Keep even M and f
fixed. We prove sharp criteria for an entire family of examples, and
exhibit all three behaviors at the same nonzero c.

Use M = (ℝ/ℤ)² × ℝ and the projection f to the torus Bℤ². The
projection is a homotopy equivalence. In the global periodic frame
write a two-form as A dy∧dt + B dt∧dx + C dx∧dy. Smooth periodic
coefficients with A_x + B_y + C_t = 0 are exactly the closed smooth
two-forms. Identify H² with ℝ by the period on the unit torus,
which generates H₂. Thus the pulled-back class c is specified by
integral C = c on each slice. These are coordinate definitions.

For any smooth positive b(t) take the metric
    b(t)⁻² dx² + dy² + dt².
In its orthonormal coframe the coefficients are A, bB, bC. For the
distance d on the quotient, written on lifts, height difference is a
lower bound. From the origin to a point over the unit square, first
moving in the zero slice and then vertically costs at most
1/b(0) + 1 + |t|. The theorem works for every d with these two
bounds. Lipschitz refers to the scalar pointwise norm, as in the post.
-/

namespace OMA.S_mo_388826

open MeasureTheory Set
open scoped ContDiff
noncomputable section

abbrev Space := (ℝ × ℝ) × ℝ
def tile : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

structure Form where
  A : Space → ℝ
  B : Space → ℝ
  C : Space → ℝ

def coeff (u : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ x y t : ℝ,
    u ((x+1,y),t) = u ((x,y),t) ∧ u ((x,y+1),t) = u ((x,y),t)

def represents (c : ℝ) (w : Form) : Prop :=
  coeff w.A ∧ coeff w.B ∧ coeff w.C ∧
  (∀ x y t : ℝ, deriv (fun z => w.A ((z,y),t)) x +
    deriv (fun z => w.B ((x,z),t)) y +
    deriv (fun z => w.C ((x,y),z)) t = 0) ∧
  ∀ t : ℝ, (∫ z in tile, w.C (z,t)) = c

def sizeAt (b : ℝ → ℝ) (w : Form) (u : Space) : ℝ :=
  Real.sqrt ((w.A u)^2 + (b u.2 * w.B u)^2 + (b u.2 * w.C u)^2)

def distances (d : Space → Space → ℝ) : Prop :=
  (∀ u v, |u.2 - v.2| ≤ d u v) ∧
  ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ tile, ∀ t, d (z,t) 0 ≤ D + |t|

def boundedRep (b : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ w : Form, represents c w ∧ ∃ K : ℝ, ∀ u, sizeAt b w u ≤ K

def lipRep (d : Space → Space → ℝ) (b : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ w : Form, represents c w ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ u v, |sizeAt b w u - sizeAt b w v| ≤ K * d u v

def rho (t : ℝ) := Real.sqrt (1+t^2)

theorem main : ∀ d : Space → Space → ℝ, distances d →
    (∀ (b : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ b → (∀ t, 0 < b t) →
      (boundedRep b c ↔ ∃ K : ℝ, ∀ t, |b t * c| ≤ K) ∧
      (lipRep d b c ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |b t * c| ≤ K * rho t)) ∧
    (boundedRep (fun _ => 1) 1 ∧ lipRep d (fun _ => 1) 1) ∧
    (¬ boundedRep rho 1 ∧ lipRep d rho 1) ∧
    (¬ boundedRep (fun t => 1+t^2) 1 ∧ ¬ lipRep d (fun t => 1+t^2) 1) := by
  sorry

end
end OMA.S_mo_388826
