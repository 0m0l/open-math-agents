import Mathlib

/-!
# Does the $D$-property have universal objects?

Does every topological space admit a continuous map into a $D$-space through which
every continuous map to a $D$-space factors uniquely?
See https://mathoverflow.net/questions/216314.

The space $[0,\omega_1)$ of countable ordinals with the order topology gives a negative
answer. The domain is the subtype below `Ordinal.omega 1` with the inherited topology.
The two clauses refute the reflection in all topological spaces, as phrased in the
question, and in the category of $T_1$ spaces. The same Hausdorff domain works in both.

The independent universe `v` allows a candidate reflection in any carrier universe.
The first clause tests spaces in `Type 0`, which contains the Sierpiński space.
The second tests $T_1$ spaces in `Type (max (u + 1) v)`, a universe large enough
for cofinite test spaces formed from either carrier. Testing one universe weakens
the universal property a candidate must satisfy, so refuting existence with these
tests also rules out candidates with the property across all universes.

`IsDSpace` uses open neighborhood assignments. Every neighborhood assignment can
be shrunk pointwise to the interiors of its sets. A kernel that covers by those
interiors also covers by the original neighborhoods.

The failure of the $D$-property for $[0,\omega_1)$ is classical. See Gary Gruenhage,
*A survey of D-spaces*, §2, https://webhome.auburn.edu/~gruengf/papers/dsurv7.pdf.
The reflection obstructions using the Sierpiński space and cofinite spaces are the
arguments developed here.
-/

namespace OMA.S_mo_216314

open Set TopologicalSpace

universe u v

/-- Every open neighborhood assignment has a closed discrete covering kernel. -/
def IsDSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ N : X → Opens X, (∀ x, x ∈ N x) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ ∀ x : X, ∃ d ∈ D, x ∈ N d

theorem main :
    let X := ↥(Iio (Ordinal.omega (1 : Ordinal.{u})))
    (¬ ∃ (Y : Type v) (tY : TopologicalSpace Y),
      letI := tY
      ∃ e : C(X, Y), IsDSpace Y ∧
        ∀ (Z : Type) (tZ : TopologicalSpace Z),
          letI := tZ
          IsDSpace Z → ∀ f : C(X, Z), ∃! g : C(Y, Z), g.comp e = f) ∧
    (¬ ∃ (Y : Type v) (tY : TopologicalSpace Y),
      letI := tY
      ∃ e : C(X, Y), T1Space Y ∧ IsDSpace Y ∧
        ∀ (Z : Type (max (u + 1) v)) (tZ : TopologicalSpace Z),
          letI := tZ
          T1Space Z → IsDSpace Z → ∀ f : C(X, Z), ∃! g : C(Y, Z), g.comp e = f) := by
  sorry

end OMA.S_mo_216314
