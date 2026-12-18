import Mathlib

/-!
# Which polytopal fans are secondary?

Source: https://mathoverflow.net/questions/199579

The question asks which polytopal fans in the height space ℝⁿ are the secondary
fan of a (d−1)-dimensional polytope with n vertices in ℝᵈ. Here the input fan is
given in these height coordinates, and fans are families of closed cones.

The recognition criterion uses the intersection L of the input cones. It must
be a d-dimensional linear subspace containing the constant heights. Each
coordinate must be the unique maximum of some vector of L. For each height w,
test every vertex index subset S for feasibility: a vector of L must agree
with w on S and lie strictly below w at every other index. Partition the
heights by their answers to these finite lists of feasibility tests. The
closures of the classes must be precisely the input cones.

A realizing configuration is normalized to lie in a hyperplane f(x) = 1.
Translation allows this normalization without changing its lifted
subdivisions. Injectivity of the linear-functional evaluation map says that
the points linearly span ℝᵈ, so their affine hull is the entire normalized
hyperplane. Each listed point must be strictly exposed by a linear
functional, which for a finite configuration means that the points are
distinct and are exactly the vertices of their convex hull. A lower face
projects to the convex hull of the indices on which its supporting graph
agrees with the lift. With all points vertices, the projected cell uniquely
determines this index set.
-/

namespace OMA.S_mo_199579

open Set
open scoped BigOperators

abbrev Heights (n : ℕ) := Fin n → ℝ

noncomputable def pairing {n : ℕ} (a b : Heights n) : ℝ :=
  ∑ i, a i * b i

/-- The normal cone of the face of V's convex hull maximizing the functional w. -/
def normalCone {n : ℕ} (V : Finset (Heights n)) (w : Heights n) : Set (Heights n) :=
  {v | ∀ p ∈ V, (∀ q ∈ V, pairing w q ≤ pairing w p) →
    ∀ q ∈ V, pairing v q ≤ pairing v p}

def IsPolytopalFan {n : ℕ} (F : Set (Set (Heights n))) : Prop :=
  ∃ V : Finset (Heights n), V.Nonempty ∧ F = range (normalCone V)

/-- Evaluate a linear functional at the listed points of the configuration. -/
noncomputable def evaluate {n d : ℕ} (p : Fin n → Heights d) :
    Heights d →ₗ[ℝ] Heights n where
  toFun a i := pairing a (p i)
  map_add' a b := by
    ext i
    simp [pairing, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    ext i
    simp [pairing, Finset.mul_sum, mul_assoc]

def IsVertexConfiguration {n d : ℕ} (p : Fin n → Heights d) : Prop :=
  Function.Injective (evaluate p) ∧
    (∃ a : Heights d, ∀ i, pairing a (p i) = 1) ∧
    ∀ i, ∃ a : Heights d, ∀ j, j ≠ i → pairing a (p j) < pairing a (p i)

def liftedCells {n d : ℕ} (p : Fin n → Heights d) (w : Heights n) :
    Set (Set (Fin n)) :=
  {S | ∃ a : Heights d, (∀ i, pairing a (p i) ≤ w i) ∧
    ∀ i, pairing a (p i) = w i ↔ i ∈ S}

/-- Closed cones of heights inducing each regular subdivision. -/
def secondaryFan {n d : ℕ} (p : Fin n → Heights d) : Set (Set (Heights n)) :=
  range fun w => closure {v | liftedCells p v = liftedCells p w}

/-- Lower support test using only the subspace cut out by the input cones. -/
def supportProfile {n : ℕ} (L : Submodule ℝ (Heights n)) (w : Heights n) :
    Set (Set (Fin n)) :=
  {S | ∃ a ∈ L, (∀ i, a i ≤ w i) ∧ ∀ i, a i = w i ↔ i ∈ S}

theorem main :
    ∀ (n d : ℕ) (_ : 0 < n) (_ : 0 < d)
      (F : Set (Set (Heights n))) (_ : IsPolytopalFan F),
    (∃ p : Fin n → Heights d, IsVertexConfiguration p ∧ F = secondaryFan p) ↔
    ∃ L : Submodule ℝ (Heights n),
      (L : Set (Heights n)) = ⋂₀ F ∧
      Module.finrank ℝ L = d ∧
      (fun _ => 1) ∈ L ∧
      (∀ i, ∃ a ∈ L, ∀ j, j ≠ i → a j < a i) ∧
      F = range (fun w => closure {v | supportProfile L v = supportProfile L w}) := by
  sorry

end OMA.S_mo_199579
