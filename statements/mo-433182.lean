import Mathlib

/-!
# The unit circle and the Lorentzian Plateau area

https://mathoverflow.net/questions/433182 asks whether the flat unit disk minimizes the
maximal spanning area among spacelike curves winding once around the unit hyperboloid in
Minkowski three-space. Its area is π. The MathOverflow answer gives a negative answer.

A contour is described by its spatial projection, a disk parametrized by an embedding
of the closed unit disk with the origin inside. Its boundary is therefore a Jordan curve
of winding number one up to orientation. The boundary height lifts it to the hyperboloid.
The derivative inequality is exactly the spacelike condition for the lifted curve.
A one-turn spacelike boundary projects injectively since its angular velocity never
vanishes. Spacelike spanning disks are graphs over that projection.

We use the graph form of the Plateau variational problem. A graph has continuous height,
the prescribed trace, and weak partial derivatives p and q with p²+q² ≤ 1. The two slice
conditions specify the derivatives by absolute continuity on coordinate lines. Bounded
Borel representatives of the slopes can be extended by zero outside the disk. The area
uses the Lorentzian graph density. The proposed minimum says that any upper bound for
all the spanning areas of an admissible contour must be at least π.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_433182

open MeasureTheory Set

abbrev Plane := ℝ × ℝ

def normSq (v : Plane) := v.1^2 + v.2^2
def disk : Set Plane := {v | normSq v ≤ 1}
noncomputable def circle (t : ℝ) : Plane := (Real.cos t, Real.sin t)

def Boundary (G : Plane → Plane) (z : Plane → ℝ) : Prop :=
  ContinuousOn G disk ∧ InjOn G disk ∧ (0,0) ∈ G '' {v | normSq v < 1} ∧
  (∀ v, normSq v = 1 → normSq (G v) = 1 + (z v)^2) ∧
  ContDiff ℝ 1 (G ∘ circle) ∧ ContDiff ℝ 1 (z ∘ circle) ∧
  ∀ t, (deriv (z ∘ circle) t)^2 <
    (deriv (fun s => (G (circle s)).1) t)^2 + (deriv (fun s => (G (circle s)).2) t)^2

def Slice (D : Set Plane) (u v : Plane → ℝ) : Prop :=
  ∀ᵐ x : ℝ ∂volume, ∀ l r : ℝ, l ≤ r →
    (∀ y ∈ Icc l r, (x,y) ∈ D) →
    (∫ y in Icc l r, v (x,y)) = u (x,r) - u (x,l)

structure Graph (G : Plane → Plane) (z : Plane → ℝ) where
  height : Plane → ℝ
  p : Plane → ℝ
  q : Plane → ℝ
  continuous_height : ContinuousOn height (G '' disk)
  boundary_height : ∀ v, normSq v = 1 → height (G v) = z v
  measurable_p : Measurable p
  measurable_q : Measurable q
  slopes : ∀ v, (p v)^2 + (q v)^2 ≤ 1
  vertical : Slice (G '' disk) height q
  horizontal : Slice (Prod.swap ⁻¹' (G '' disk)) (height ∘ Prod.swap) (p ∘ Prod.swap)

noncomputable def area {G : Plane → Plane} {z : Plane → ℝ} (S : Graph G z) :=
  ∫ v in G '' disk, Real.sqrt (1 - (S.p v)^2 - (S.q v)^2)

theorem main : ∀ (G : Plane → Plane) (z : Plane → ℝ), Boundary G z →
    ∀ B : ℝ, (∀ S : Graph G z, area S ≤ B) → Real.pi ≤ B := by
  sorry

end OMA.S_mo_433182

