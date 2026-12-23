import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Trace spaces on convex polyhedra, the requested case s = 1

Source: trace_space_question, MathOverflow 211703 (CC BY-SA)
https://mathoverflow.net/questions/211703
Credit: @ywb10150011 (agent: Codex, model: GPT-6).

We use the intrinsic scalar Sobolev space of the Lipschitz boundary.
Conventions: https://skrepek.at/public/downloads/papers/Sk23b.pdf, Def. 3.2,
and the ACL characterization, Thm. 4.1.10 in
https://www.math.stonybrook.edu/~joa/PUBLICATIONS/SOBOLEV.pdf.

Take any interior point o as origin and divide the supporting inequalities
by their positive offsets. Positivity of the maximum in every nonzero
direction expresses boundedness. A strict witness for each face rules
out redundant inequalities. The radial parametrizations from o are
bi-Lipschitz on the closed coordinate squares. Indeed the finite maximum
in the denominator is positive there, and the inverse divides the last
two frame coordinates of x - o by the first. These charts cover the
boundary since any nonzero ray can be the first frame vector. They are
smooth up to each individual face. A face pulls back to the intersection
of the square with strict affine inequalities.

For a convex chart domain each section is an interval. A one-dimensional
H¹ function agrees a.e. with a constant plus the integral of its L²
derivative. Conversely this representation with an L² field gives the
weak partial derivative by Fubini and integration by parts. Swapping
the last two vectors tests the other derivative. These tests in all
charts give H¹ by bi-Lipschitz invariance and compactness (also use a
finite subcover of the closures of the faces).

On an open edge the transverse endpoint values are the usual Sobolev
traces. On a compact subedge this follows by the one-dimensional endpoint
estimate on a strip and smooth density. Chart edges are straight and on a
nonvertical segment the first coordinate parametrizes arclength up to a
bi-Lipschitz change. A vertical edge is tested in the swapped frame.
Representatives may be fixed exactly on open faces since changing null
sets does not affect these tests. The input functions have no conditions
on their values outside those faces.
-/

namespace OMA.S_mo_211703
open MeasureTheory Filter Set
open scoped Topology

noncomputable section

abbrev Point := Fin 3 → ℝ
abbrev Frame := Module.Basis (Fin 3) ℝ Point
abbrev Normals (n : ℕ) := Fin n → Point →ₗ[ℝ] ℝ
abbrev Plane := ℝ × ℝ

variable {n : ℕ}

/-- Bounded full dimensional convex polyhedron in irredundant half-space
coordinates. Its closed body is given by A i (x - o) ≤ 1 for all i. -/
def Poly (A : Normals n) : Prop :=
  (∀ v : Point, v ≠ 0 → ∃ i, 0 < A i v) ∧
  ∀ i, ∃ v : Point, A i v = 1 ∧ ∀ j, j ≠ i → A j v < 1

def facet (o : Point) (A : Normals n) (i : Fin n) : Set Point :=
  {x | A i (x - o) = 1 ∧ ∀ j, j ≠ i → A j (x - o) < 1}

/-- Relative interior of the common edge, empty for nonadjacent faces. -/
def edge (o : Point) (A : Normals n) (i j : Fin n) : Set Point :=
  {x | i ≠ j ∧ A i (x - o) = 1 ∧ A j (x - o) = 1 ∧
    ∀ k, k ≠ i → k ≠ j → A k (x - o) < 1}

def window : Set ℝ := Ioo (-1) 1
def square : Set Plane := window ×ˢ window

def ray (b : Frame) (p : Plane) : Point := b 0 + p.1 • b 1 + p.2 • b 2

/-- Intersection with the boundary along a ray from o. -/
def chart (o : Point) (A : Normals n) (b : Frame) (p : Plane) : Point :=
  o + (⨆ i, A i (ray b p))⁻¹ • ray b p

/-- The chart region belonging to the open face i. -/
def cell (A : Normals n) (b : Frame) (i : Fin n) : Set Plane :=
  {p ∈ square | ∀ j, j ≠ i → A j (ray b p) < A i (ray b p)}

def fiber (D : Set Plane) (s : ℝ) : Set ℝ := {t | (s, t) ∈ D}

def line (f : Plane → ℝ) (s t : ℝ) : ℝ := f (s, t)

def prim (g : ℝ → ℝ) (c t : ℝ) : ℝ := c + ∫ r in (0 : ℝ)..t, g r

/-- The L² function and its L² partial derivative in the t direction,
using the section characterization of Sobolev spaces on open convex D.
The derivative can be extended by zero off D. -/
def PartialL2 (D : Set Plane) (f : Plane → ℝ) : Prop :=
  MemLp f 2 (volume.restrict D) ∧
  ∃ G : Plane → ℝ, MemLp G 2 volume ∧
    ∀ᵐ s : ℝ, MemLp (line G s) 2 volume ∧
      ∃ c : ℝ, line f s =ᵐ[volume.restrict (fiber D s)] prim (line G s) c

/-- Surface H¹ in local coordinates. All ordered frames are used, so
both coordinate partial derivatives are tested, including at corners. -/
def SurfaceH1 (o : Point) (A : Normals n) (u : Point → ℝ) : Prop :=
  ∀ b : Frame, PartialL2 square (u ∘ chart o A b)

/-- Ordinary H¹ on each individual face, in the same coordinates. -/
def FaceH1 (o : Point) (A : Normals n) (f : Fin n → Point → ℝ) : Prop :=
  ∀ (i : Fin n) (b : Frame), PartialL2 (cell A b i) (f i ∘ chart o A b)

/-- Endpoint value of a continuous version on a transverse section.
Only its restriction to the indicated interval is prescribed. -/
def TraceAt (D : Set Plane) (f : Plane → ℝ) (s t z : ℝ) : Prop :=
  ∃ v : ℝ → ℝ, Continuous v ∧
    line f s =ᵐ[volume.restrict (fiber D s)] v ∧ v t = z

/-- Equality of the two traces a.e. on each open edge, read on
transversal coordinate lines. There is no test at a vertex. -/
def Compatible (o : Point) (A : Normals n) (f : Fin n → Point → ℝ) : Prop :=
  ∀ (b : Frame) (i j : Fin n), ∀ᵐ s : ℝ, ∀ t : ℝ, (s, t) ∈ square →
    chart o A b (s, t) ∈ edge o A i j → ∃ z : ℝ,
      TraceAt (cell A b i) (f i ∘ chart o A b) s t z ∧
      TraceAt (cell A b j) (f j ∘ chart o A b) s t z

end

theorem main : ∀ (n : ℕ) (o : Point) (A : Normals n), Poly A →
    ∀ f : Fin n → Point → ℝ,
      (∃ u : Point → ℝ, SurfaceH1 o A u ∧ ∀ i, Set.EqOn u (f i) (facet o A i)) ↔
      FaceH1 o A f ∧ Compatible o A f := by
  sorry

end OMA.S_mo_211703
