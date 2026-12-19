import Mathlib

/-!
# Foliated circle bundles whose Euler class is torsion

Mehdi Yazdi, https://mathoverflow.net/questions/356036

Every torsion class in the second integral cohomology of a closed manifold
is the Euler class of a transversely smooth foliated oriented circle bundle
over that manifold.

The question allows closed manifolds of any dimension. The base is compact,
Hausdorff, second countable and smoothly charted on Euclidean space of arbitrary
finite dimension, with no boundary. The author's comment describes the bundles
as smooth circle bundles, and Miyoshi's holonomy correspondence in §2 assumes
a Cʳ base for Cʳ foliated bundles, here with r = ∞. The smoothness specified
in the bracketed clarification is transverse smoothness of the foliation.

The first paragraph specifies the structure group and a codimension-one
foliation transverse to the fibers. We use its holonomy description, as in
the proposition in §2 of Miyoshi's 1997 paper. After identifying each fiber
with ℝ/ℤ, a singular edge has backward transport by an orientation-preserving
smooth circle diffeomorphism, encoded by a smooth increasing lift with smooth
inverse on ℝ. Reduction modulo integer translations gives the triangle
composition law. Singular edges and triangles present the fundamental
groupoid, so these maps are exactly flat transport. On simply connected
coordinate neighborhoods the transport gives product charts in which the
foliation is horizontal.

The question asks for equality in integral cohomology. We use singular
2-cocycle representatives modulo coboundaries. Torsion means a positive
integer multiple is a coboundary. The Euler cocycle is the integer
translation by which backward transport along 01 composed with 12 differs
from backward transport along 02, with the map for 12 applied first.
This gives the obstruction with boundary 01 + 12 − 02.
Changing the edge lifts changes this cocycle by a coboundary.

The title claim is settled in the first comment and in the update citing
Miyoshi's 2001 paper. See https://mathoverflow.net/questions/356036#comment-894515.

Not stated here: the follow-up asking whether adding any torsion class
preserves realizability for general foliated circle bundles is a separate
claim. The thread settles the torsion realization claim named in the title.

Controls: for cyclic groups of orders 1, 2, 3 and 5, checked that the defect
of the translation lifts by a/m is the carry cocycle, that the alternating
coboundary vanishes, and that multiplying the defect by m gives the
coboundary of the integer representatives. Also checked cancellation of
all six edge coefficients in the alternating sum of the boundaries of
the four faces of a tetrahedron.
-/

namespace OMA.S_mo_356036

open scoped ContDiff Manifold

universe u

abbrev SingularSimplex (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

noncomputable def face {X : Type u} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 2)) (s : SingularSimplex X (n + 1)) : SingularSimplex X n :=
  s.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

noncomputable def coboundaryOne {X : Type u} [TopologicalSpace X] (b : SingularSimplex X 1 → ℤ)
    (s : SingularSimplex X 2) : ℤ :=
  b (face 0 s) - b (face 1 s) + b (face 2 s)

def IsTwoCocycle {X : Type u} [TopologicalSpace X] (c : SingularSimplex X 2 → ℤ) :
    Prop :=
  ∀ s : SingularSimplex X 3,
    c (face 0 s) - c (face 1 s) + c (face 2 s) - c (face 3 s) = 0

structure CircleDiffeoLift where
  map : ℝ ≃o ℝ
  smooth : ContDiff ℝ ∞ map
  smoothInverse : ContDiff ℝ ∞ map.symm
  commuteInt : ∀ (t : ℝ) (k : ℤ), map (t + (k : ℝ)) = map t + (k : ℝ)

structure FoliatedCircleBundle (X : Type u) [TopologicalSpace X] where
  transport : SingularSimplex X 1 → CircleDiffeoLift
  triangle : ∀ s : SingularSimplex X 2, ∃ k : ℤ, ∀ t : ℝ,
    (transport (face 2 s)).map ((transport (face 0 s)).map t) =
      (transport (face 1 s)).map t + (k : ℝ)

def FoliatedCircleBundle.HasEulerClass {X : Type u} [TopologicalSpace X]
    (B : FoliatedCircleBundle X) (c : SingularSimplex X 2 → ℤ) : Prop :=
  ∃ b : SingularSimplex X 1 → ℤ, ∀ (s : SingularSimplex X 2) (t : ℝ),
    (B.transport (face 2 s)).map ((B.transport (face 0 s)).map t) =
      (B.transport (face 1 s)).map t + ((c s + coboundaryOne b s : ℤ) : ℝ)

theorem main :
    ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [SecondCountableTopology X] [ChartedSpace (Fin n → ℝ) X]
      [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ X]
      (c : SingularSimplex X 2 → ℤ),
      IsTwoCocycle c →
      (∃ (m : ℕ) (b : SingularSimplex X 1 → ℤ),
        0 < m ∧ ∀ s, (m : ℤ) * c s = coboundaryOne b s) →
      ∃ B : FoliatedCircleBundle X, B.HasEulerClass c := by
  sorry

end OMA.S_mo_356036
