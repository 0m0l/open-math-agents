import Mathlib

/-!
# An upper bound for the number of crystallographic groups

Source: https://mathoverflow.net/questions/127213 (Dietrich Burde)
Credit: @asternberg

We give a single exponential upper bound for every dimension, including
for the torsion-free groups in the update. In the notation below the log
of the bound is O(d^5 log²(d+2)). The lower estimate in the question is
not needed for the upper bound.

As in the first Bieberbach theorem, use the full translation lattice and
finite point group description of Euclidean crystallographic groups. The
space is real coordinate space with its ordinary Euclidean dot product.
The condition on linear parts says the affine maps are isometries. The
translation vectors span and have finite intersection with every bounded
ball. These are the standard lattice conditions. Count up to conjugation
by arbitrary invertible affine transformations, the usual affine classes.
This also bounds the number of abstract isomorphism classes since affine
conjugation gives an isomorphism. See Burde, Crystallographic actions on
Lie groups and post-Lie algebra structures, Section 2.

The conclusion bounds every pairwise inequivalent family, with no need
to assume the family is finite. In particular one can restrict the family
to Bieberbach groups (every nonidentity element has infinite order).
-/

namespace OMA.S_mo_127213

abbrev V (d : ℕ) := Fin d → ℝ
abbrev A (d : ℕ) := V d ≃ᵃ[ℝ] V d
abbrev Lin (d : ℕ) := V d ≃ₗ[ℝ] V d
abbrev SG (d : ℕ) := Subgroup (A d)

noncomputable def tr {d : ℕ} (x : V d) : A d := AffineEquiv.constVAdd ℝ (V d) x

def lattice {d : ℕ} (G : SG d) : Set (V d) := {x | tr x ∈ G}
def rotations {d : ℕ} (G : SG d) : Set (Lin d) := AffineEquiv.linear '' (G : Set (A d))

def crystal {d : ℕ} (G : SG d) : Prop :=
  (∀ g ∈ G, ∀ x y, dotProduct (g.linear x) (g.linear y) = dotProduct x y) ∧
  (rotations G).Finite ∧ Submodule.span ℝ (lattice G) = ⊤ ∧
    ∀ R : ℝ, {x ∈ lattice G | dotProduct x x ≤ R}.Finite

def equivalent {d : ℕ} (G H : SG d) : Prop :=
  ∃ u : A d, ∀ g : A d, g ∈ G ↔ u*g*u⁻¹ ∈ H

def gridSize (d : ℕ) := (2*(d+1)+1)^d
def cosetBound (d : ℕ) := (gridSize d)^(d+1)
def scalarCount (m : ℕ) := (m+1)*(2*m+1)
def alphabet (d : ℕ) :=
  (scalarCount (gridSize d))^(d*d) * (scalarCount (cosetBound d))^d
def upper (d : ℕ) := (alphabet d + 1)^(Nat.log 2 (cosetBound d) + 1)

theorem main : ∀ d : ℕ, 0 < d → ∀ S : Set (SG d),
    (∀ G ∈ S, crystal G) → S.Pairwise (fun G H => ¬equivalent G H) →
      S.Finite ∧ S.ncard ≤ upper d := by
  sorry

end OMA.S_mo_127213
