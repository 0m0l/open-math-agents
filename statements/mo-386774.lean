import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.LocallyFinite

/-!
# When do toric Bézier parametrizations glue?

Source: giulio bullsaver, MathOverflow 386774, "Toric Bézier patches".
https://mathoverflow.net/questions/386774/toric-b%C3%A9zier-patches
We use the parametrization of García-Puente and Sottile, Linear Precision
for Parametric Patches, Example 3.5, formula (3.6), arXiv:0706.2116.

Take X to be the global polytope and A the union of all lattice labels.
Use the common coordinate simplex, extending each patch by zero in the
missing labels, and divide homogeneous coordinates by their sum. We study
gluing at the given parameter values, without reparametrizing the pieces.

On each cell h gives the facet inequalities h_j(x) ≥ 0. At an active label
a the integer exponent e(a,j) is the facet height h_j(a). Unused indices
have zero weight. The last field says every minimal face contains an active
label, automatic when the labels include all vertices. We prove the result
for arbitrary continuous facet functions with this incidence property,
so no regularity of the subdivision or simplicity of the polytopes is needed.

The first criterion is for a unique continuous gluing. The second is for
agreement with the given global patch. Both use explicit polynomial minors
in the facet functions and weights, including on boundaries. The third is a
general obstruction at an internal seam. A label of the global patch missing
from the local cell or off its incident face prevents agreement at a point
in the global interior, even if the local pieces glue to each other.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_386774

structure Patch (X A : Type) [TopologicalSpace X] where
  n : ℕ
  h : Fin n → X → ℝ
  hc : ∀ j, Continuous (h j)
  e : A → Fin n → ℕ
  w : A → ℝ
  hw : ∀ a, 0 ≤ w a
  faces : ∀ x, (∀ j, 0 ≤ h j x) →
    ∃ a, 0 < w a ∧ ∀ j, h j x = 0 → e a j = 0

variable {X A : Type} [TopologicalSpace X]

def cell (p : Patch X A) : Set X := {x | ∀ j, 0 ≤ p.h j x}

noncomputable def raw (p : Patch X A) (x : X) (a : A) : ℝ :=
  p.w a * ∏ j, (p.h j x) ^ p.e a j

noncomputable def point [Fintype A] (p : Patch X A) (x : X) (a : A) : ℝ :=
  raw p x a / ∑ b, raw p x b

def minors (p q : Patch X A) (x : X) : Prop :=
  ∀ a b, raw p x a * raw q x b = raw q x a * raw p x b

theorem main :
    ∀ {X A I : Type} [TopologicalSpace X] [Fintype A] [Finite I]
      (g : Patch X A) (p : I → Patch X A),
    (∀ x, x ∈ cell g) → (∀ x, ∃ i, x ∈ cell (p i)) →
    ((∃! f : X → A → ℝ, Continuous f ∧ ∀ i x, x ∈ cell (p i) → f x = point (p i) x) ↔
      ∀ i j x, x ∈ cell (p i) → x ∈ cell (p j) → minors (p i) (p j) x) ∧
    ((∀ i x, x ∈ cell (p i) → point (p i) x = point g x) ↔
      ∀ i x, x ∈ cell (p i) → minors (p i) g x) ∧
    (∀ i x, x ∈ cell (p i) → (∀ j, 0 < g.h j x) →
      ∀ a, 0 < g.w a →
        ((p i).w a = 0 ∨ ∃ j, (p i).h j x = 0 ∧ (p i).e a j ≠ 0) →
        point (p i) x a = 0 ∧ 0 < point g x a ∧ point (p i) x ≠ point g x) := by
  sorry

end OMA.S_mo_386774
