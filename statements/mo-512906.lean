import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
MathOverflow 512906 asks for explicit classes and allows concrete examples.
Take the singular projective conic XY = 0 in the complex projective plane,
stratified by the node [0:0:1] and its complement. Use integer coefficients
and the complex dual to middle-perversity allowable singular chains.
In degrees i = 0, 1 the inverse image of the codimension-two stratum must
lie in the (i - 2 + 0)-skeleton, which is empty. Thus generators are
respectively points and paths in the regular part. Their faces are allowable.
There are no degree-zero coboundaries except zero. So the following endpoint
condition on functions computes IH⁰ directly, without any quotient choices.

Off the node, scale to X + Y = 1. This chart carries its subspace topology.
We construct every class by its values on the two components. In particular
the first indicator does not even extend to an ordinary zero-cocycle.
For this obstruction we pull ordinary cocycles back to homogeneous triples
along the continuous projection, so it suffices to exclude such a pullback.
-/

namespace OMA.S_mo_512906

abbrev Regular := {p : ℂ × ℂ × ℂ // p.1 * p.2.1 = 0 ∧ p.1 + p.2.1 = 1}
abbrev Cone := {p : ℂ × ℂ × ℂ // p.1 * p.2.1 = 0 ∧ p ≠ (0, 0, 0)}

noncomputable def left (z : ℂ) : Regular := ⟨(1, 0, z), by simp⟩
noncomputable def right (z : ℂ) : Regular := ⟨(0, 1, z), by simp⟩

def cocycle {X : Type} [TopologicalSpace X] (f : X → ℤ) : Prop :=
  ∀ γ : unitInterval → X, Continuous γ → f (γ 0) = f (γ 1)

noncomputable def classes (a b : ℤ) (p : Regular) : ℤ :=
  if p.val.1 = 0 then b else a

theorem main :
    (∀ x y z : ℂ, x * y = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ∃! r : ℂ, r ≠ 0 ∧ ∃ p : Regular, p.val = (r * x, r * y, r * z)) ∧
    (∀ a b : ℤ, cocycle (classes a b) ∧ classes a b (left 0) = a ∧
      classes a b (right 0) = b) ∧
    (∀ f : Regular → ℤ, cocycle f → f = classes (f (left 0)) (f (right 0))) ∧
    ¬ ∃ g : Cone → ℤ, cocycle g ∧
      ∀ (p : Regular) (q : Cone), q.val = p.val → g q = classes 1 0 p := by
  sorry

end OMA.S_mo_512906
