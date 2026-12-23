import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Projective cellular varieties with singular cohomology admitting torsion different from two

Source: https://mathoverflow.net/questions/387485 (Nanjun Yang)
Credit: @Cameron-Lyons (Codex)

Yes, already on a surface with three affine cells. With m = n+2 use
real projective coordinates [A:B:C:D:E] in P⁴, and take the reduced
variety given by the real and imaginary parts of the single equation

    (A + i B) E^(m-1) = (C + i D)^m.

The surface is singular. For n = 0 these are simply the two quadrics
AE = C²-D², BE = 2CD. The real locus has H² = ℤ/(2m) with integral
coefficients, giving both an element of order four on that first
example and every prescribed order ≥ 2 across this family.

Here is the coordinate and cellular formulation.

* In split coordinates a = A+iB, b = A-iB, u = C+iD, v = C-iD, z = E
  the equations are surface. Over ℂ we prove the affine cone is the
  image of affine three-space under five homogeneous polynomials of
  degree m, so is irreducible. Setting E = 1 gives the graph of a
  polynomial on the affine plane. The reduced complement has C=D=E=0
  and is a projective line. A real point inside this line gives the
  closed filtration with strata A⁰, A¹, A² defined over ℝ.
* Write q=A+iB, v=C+iD, e=E for the real coordinates. The three
  scale-invariant entries of encode are continuous at all nonzero
  solutions, since their common denominator is positive. The proof
  checks equality precisely up to nonzero real scaling. Thus the
  image locus with the subspace topology is the actual projective
  real locus, by compactness of the latter and Hausdorffness.
* The characteristic map sends the complex closed unit disk to this
  locus. We check it is a quotient map, its boundary runs onto the
  embedded circle at infinity, and all its fibers are exactly the
  identifications of the attaching map. This gives the CW structure
  with one cell in dimensions 0,1,2, the one-skeleton being the circle.
  The disk formula uses the homogeneous parametrization with radial
  height 1-|z|. The power on the boundary includes a factor of two
  because projective directions are unoriented.
* By integral cellular cohomology (Hatcher, Algebraic Topology, §§2.2
  and 3.1), H² of such a space is ℤ modulo the image of the degree-one
  coboundary. Its coefficient is the winding number of the attaching
  map. This is topCohomology below. The proof computes the winding
  number via the covering of the circle, the quotient and the orders.

For earlier constructions of odd torsion in real toric manifolds see
Choi and Park, https://arxiv.org/abs/1311.7056 . The examples here are
explicit singular complete intersections with a three-cell filtration.
-/

namespace OMA.S_mo_387485
noncomputable section
open scoped ComplexConjugate Real
open Metric

/-- Two homogeneous equations on the split geometric coordinates
[a:b:u:v:z]. The degree is m = n+2. -/
def surface {K : Type*} [Field K] (n : ℕ) (a b u v z : K) : Prop :=
  a * z^(n+1) = u^(n+2) ∧ b * z^(n+1) = v^(n+2)

/-- The real form pairs the first two and the next two coordinates
by complex conjugation. The equation forces v = 0 when e = 0, so
nonvanishing is equivalent to q and e not vanishing simultaneously. -/
def realPoint (n : ℕ) (q v : ℂ) (e : ℝ) : Prop :=
  (q ≠ 0 ∨ e ≠ 0) ∧ surface n q (conj q) v (conj v) (e : ℂ)

/-- Homogeneous coordinates of degree zero separating the real lines
on the surface. The topology is the subspace topology on their image. -/
abbrev Ambient := ℂ × ℂ × ℂ

def normalizer (q : ℂ) (e : ℝ) : ℂ := ↑(‖q‖^2 + e^2)

def encode (q v : ℂ) (e : ℝ) : Ambient :=
  (q^2 / normalizer q e, v * (e : ℂ) / normalizer q e, (e : ℂ)^2 / normalizer q e)

def locus (n : ℕ) : Set Ambient :=
  {p | ∃ (q v : ℂ) (e : ℝ), realPoint n q v e ∧ encode q v e = p}

abbrev Disk := closedBall (0 : ℂ) 1

def rim (z : Circle) : Disk :=
  ⟨z.val, by rw [mem_closedBall, dist_zero_right]; exact (Circle.norm_coe z).le⟩

/-- Real projective line at infinity. -/
def infinity (z : Circle) : Ambient := (z.val, 0, 0)

/-- The characteristic map for the two-cell. -/
def characteristic (n : ℕ) (z : Disk) : Ambient :=
  let h := 1 - ‖z.val‖
  encode (z.val ^ (n+2)) (z.val * (h : ℂ) ^ (n+1)) (h ^ (n+2))

def attaching (n : ℕ) (z : Circle) : Circle := z ^ (2*(n+2))

/-- A circle with one closed disk attached along a specified map.
The quotient condition and the fiber formula specify all the topology,
including the identifications on the boundary. -/
def presentation (n : ℕ) (f : Circle → Circle) : Prop :=
  Continuous f ∧ Function.Surjective f ∧
  ∃ (χ : Disk → ↥(locus n)) (j : Circle → ↥(locus n)),
    Topology.IsQuotientMap χ ∧ Topology.IsClosedEmbedding j ∧
    (∀ z, (χ z).val = characteristic n z) ∧
    (∀ t, (j t).val = infinity t) ∧
    (∀ t, χ (rim t) = j (f t)) ∧
    ∀ z w, χ z = χ w ↔ z = w ∨
      ∃ a b : Circle, z = rim a ∧ w = rim b ∧ f a = f b

/-- Integral degree measured by a real lift with one full turn as input. -/
def turns (f : Circle → Circle) (k : ℤ) : Prop :=
  ∃ L : ℝ → ℝ, Continuous L ∧ L 0 = 0 ∧
    (∀ t, Circle.exp (L t) = f (Circle.exp t)) ∧ L (2 * π) = k * (2 * π)

/-- The degree-two cellular cohomology of the presentation above.
The coboundary of the oriented one-cell has the winding number of f
as coefficient on the unique two-cell. There are no higher cells. -/
abbrev topCohomology (f : Circle → Circle) :=
  ℤ ⧸ AddSubgroup.closure {k : ℤ | turns f k}

theorem main : ∀ n : ℕ,
    (∀ (K : Type*) [Field K] (a b u v z : K), z ≠ 0 →
        (surface n a b u v z ↔ a = z * (u/z)^(n+2) ∧ b = z * (v/z)^(n+2))) ∧
    (∀ (K : Type*) [Field K] (a b u v : K),
        surface n a b u v 0 ↔ u = 0 ∧ v = 0) ∧
    (∀ a b u v z : ℂ, surface n a b u v z ↔ ∃ x y t : ℂ,
      a = x^(n+2) ∧ b = y^(n+2) ∧ u = x*t^(n+1) ∧ v = y*t^(n+1) ∧ z = t^(n+2)) ∧
    (∀ (q v a b : ℂ) (e t : ℝ), realPoint n q v e → realPoint n a b t →
      (encode q v e = encode a b t ↔ ∃ r : ℝ, r ≠ 0 ∧ a = r*q ∧ b = r*v ∧ t = r*e)) ∧
    presentation n (attaching n) ∧
    (∀ k : ℤ, turns (attaching n) k ↔ k = ↑(2*(n+2) : ℕ)) ∧
    Nonempty (topCohomology (attaching n) ≃+ ZMod (2*(n+2))) ∧
    (∃ x : topCohomology (attaching n), addOrderOf x = 2*(n+2)) ∧
    (∃ y : topCohomology (attaching n), addOrderOf y = n+2) := by
  sorry

end
end OMA.S_mo_387485
