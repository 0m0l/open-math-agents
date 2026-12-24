import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Can mesh Laplacians detect collision and determine intersection area?

Source: https://mathoverflow.net/questions/456431 (HeyoItsMateo)
Credit: @samuelkahessay

The proposed reconstruction starts with the graph Laplacian. We ask whether
its data determine the intersection of the actual embedded surfaces, even
if we also supply each center and every squared Euclidean vertex distance.
Equal inputs give equal output under any spectral reconstruction.

Rectangular box boundaries are closed polyhedral surfaces. Their mesh
vertices are labeled by the signs of their three local coordinates, with
edges between labels differing in one sign. The two allowed poses are the
identity and a quarter turn around the z axis. Area is two-dimensional
Hausdorff measure in the product norm, which agrees with ordinary area on
coordinate planes. Only zero versus positive area matters here.

The first obstruction compares no contact with positive-area contact. The
second tests whether requiring positive area even detects all collisions.
-/

namespace OMA.S_mo_456431

open MeasureTheory Set

abbrev Point := ℝ × ℝ × ℝ
abbrev Vertex := Bool × Bool × Bool

def meshGraph : SimpleGraph Vertex where
  Adj v w :=
    (v.1 ≠ w.1 ∧ v.2 = w.2) ∨
    (v.1 = w.1 ∧ v.2.1 ≠ w.2.1 ∧ v.2.2 = w.2.2) ∨
    (v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2 ≠ w.2.2)
  symm := by
    constructor
    rintro v w (⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr (Or.inl ⟨a.symm, b.symm, c.symm⟩)
    · exact Or.inr (Or.inr ⟨a.symm, b.symm, c.symm⟩)
  loopless := by constructor; intro v; simp

structure Box where
  center : Point
  a : ℝ
  b : ℝ
  c : ℝ
  positive : 0 < a ∧ 0 < b ∧ 0 < c
  turned : Bool

def vertex (B : Box) (v : Vertex) : Point :=
  let x := if v.1 then B.a else -B.a
  let y := if v.2.1 then B.b else -B.b
  let z := if v.2.2 then B.c else -B.c
  B.center + if B.turned then (-y, x, z) else (x, y, z)

def squaredDist (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.2.1 - q.2.1)^2 + (p.2.2 - q.2.2)^2

noncomputable def data (B : Box) : Matrix Vertex Vertex ℝ × Point × (Vertex → Vertex → ℝ) := by
  classical
  exact (meshGraph.lapMatrix ℝ, B.center, fun v w => squaredDist (vertex B v) (vertex B w))

def surface (B : Box) : Set Point :=
  {p | let x := |p.1 - B.center.1|
       let y := |p.2.1 - B.center.2.1|
       let z := |p.2.2 - B.center.2.2|
       let a := if B.turned then B.b else B.a
       let b := if B.turned then B.a else B.b
       x ≤ a ∧ y ≤ b ∧ z ≤ B.c ∧ (x = a ∨ y = b ∨ z = B.c)}

theorem main :
    (∃ A B C : Box, data A = data B ∧ Disjoint (surface B) (surface C) ∧
      0 < μH[2] (surface A ∩ surface C)) ∧
    (∃ D E : Box, (surface D ∩ surface E).Nonempty ∧ μH[2] (surface D ∩ surface E) = 0) := by
  sorry

end OMA.S_mo_456431
