import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Inseparable

namespace OMA.S_mo_289374

/-!
# MO 289374. The Beilinson–Drinfeld density equivalence

This answers the second question. Work on a finite type equidimensional
smooth atlas chart U of dimension m and relative dimension r, shrinking
to trivialize the two tangent bundles. Both density and codimension are
local for smooth surjections, so the criterion is tested on every such chart.
Use all scheme points, including nonclosed ones. At x, A is the anchor
from the rank r Lie algebroid to the tangent space. In characteristic zero
the stabilizer dimension is the kernel dimension r - rank A. Its level
sets are locally closed by the minors criterion. The codimension test
on a level set is the pointwise test m - trdeg κ(x) on it, by the
dimension formula for varieties applied to its irreducible components.

Y denotes the pullback of the classical cotangent stack, in the usual
two-term cotangent complex presentation: the zero scheme of Aᵀξ in T*U.
The following are the geometric inputs to the pointwise proof.
* The dimension of a point is the transcendence degree of its residue
  field over the ground field. It drops under proper specialization.
* Noetherian irreducible decomposition gives finitely many component
  generic points. Krull's height theorem for r equations in dimension
  2m gives the lower bound at these points.
* Over each x we have an affine linear space, the kernel of Aᵀ.
  By rank-nullity and additivity of transcendence degree in towers,
  the relative transcendence degrees are bounded by its dimension,
  with equality attained at its generic point.

These inputs concern the ambient equations and individual fibres.
No dimension bound on the boundary or density criterion is assumed.
-/

structure Chart (X Y : Type) [TopologicalSpace Y] (m r : ℕ) where
  K : X → Type
  field : ∀ x, Field (K x)
  A : ∀ x, Matrix (Fin m) (Fin r) (K x)
  π : Y → X
  rankMono : ∀ y z : Y, y ∈ closure ({z} : Set Y) →
    letI := field (π y)
    letI := field (π z)
    (A (π y)).rank ≤ (A (π z)).rank
  baseDim : X → ℕ
  baseLe : ∀ x, baseDim x ≤ m
  dim : Y → ℕ
  drop : ∀ y z : Y, y ∈ closure ({z} : Set Y) → y ≠ z → dim y < dim z
  generic : Set Y
  finite : generic.Finite
  cover : ∀ y, ∃ z ∈ generic, y ∈ closure ({z} : Set Y)
  height : ∀ z ∈ generic, 2 * m ≤ dim z + r
  fiberBound : ∀ y, letI := field (π y)
                    dim y + (A (π y)).transpose.rank ≤ baseDim (π y) + m
  fiberGeneric : ∀ x, letI := field x
                      ∃ y, π y = x ∧ dim y + (A x).transpose.rank = baseDim x + m

variable {X Y : Type} [TopologicalSpace Y] {m r : ℕ}

noncomputable def stabilizer (C : Chart X Y m r) (x : X) : ℕ :=
  letI := C.field x
  r - (C.A x).rank

def VeryGood (C : Chart X Y m r) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : X, stabilizer C x = n → n < m - C.baseDim x

theorem main :
    ∀ (X Y : Type) [TopologicalSpace Y] (m r : ℕ) (C : Chart X Y m r),
      VeryGood C ↔ Dense {y : Y | stabilizer C (C.π y) = 0} := by
  sorry

end OMA.S_mo_289374
