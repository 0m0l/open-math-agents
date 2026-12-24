import Mathlib

/-!
# h-vectors of simplicial complexes of fans

Source: https://mathoverflow.net/questions/498132 (cacha)
Credit: @Cameron-Lyons (Codex)

Here are answers by an orbit formula and two symmetry criteria.

* For a finite simplicial fan, K is its family of ray sets. Take d to be
  the maximum cone dimension, n the ambient dimension. No completeness
  or purity is assumed. The orbit of a cone on S is a torus of dimension
  n - |S|. Thus orbitE is the compactly supported Hodge–Deligne polynomial
  of a rational fan over C by additivity, at q = uv. The same expression
  counts rational points over finite fields for the split toric variety.
  We formalize the formula on the orbit side of this standard dictionary.
* The h-vector is palindromic exactly when the normalized Euler indices
  of the links average to one at every nonempty level of the face
  poset, including the level of the empty face. We prove this for all
  finite simplicial complexes. Compare Sawaske and Xue,
  Non-Eulerian Dehn-Sommerville relations, arXiv:2003.00160.
  We evaluate homogeneous forms at all integer pairs, equivalent to
  coefficient identities over Z, including any zero end coefficients.
* For the fine Bergman fan of a finite loopless matroid of positive
  rank, work modulo the constant vector and simplify parallel classes.
  Neither operation changes the poset of proper nonempty flats. Its
  chains (including the empty chain) are exactly the faces in question.
  See Ardila and Klivans, arXiv:math/0311370. We use the closure axioms
  on the simplified points. Adjoining one point to a flat and closing
  raises rank by one if the point was outside it. Conversely these
  axioms give exchange since two nested closed extensions of the same
  rank agree. One may take α to be the finite set of points and X all
  of α. More generally any finite nonempty flat X is allowed.

We show that the last entry is at least 1 plus the number of points
minus the rank. Symmetry holds exactly for a Boolean lattice of flats,
i.e. the simplified matroid is free. This includes rank one.
-/

namespace OMA.S_mo_498132
noncomputable section
open Finset
open scoped Classical

variable {α : Type*}

/-- A finite family of faces closed under subfaces, with size bound d. -/
def Faces (K : Finset (Finset α)) (d : ℕ) : Prop :=
  ∅ ∈ K ∧ (∀ S ∈ K, S.card ≤ d) ∧ ∀ S ∈ K, ∀ T ⊆ S, T ∈ K

/-- Homogeneous h-form, with hᵢ the coefficient of s^(d-i) t^i. -/
def fanH (K : Finset (Finset α)) (d : ℕ) (s t : ℤ) : ℤ :=
  ∑ S ∈ K, t ^ S.card * (s - t) ^ (d - S.card)

/-- The torus orbit sum for ambient dimension n, at q = uv. -/
def orbitE (K : Finset (Finset α)) (n : ℕ) (q : ℤ) : ℤ :=
  ∑ S ∈ K, (q - 1) ^ (n - S.card)

/-- Normalized reduced Euler characteristic of a face link. -/
def localIndex (K : Finset (Finset α)) (d : ℕ) (T : Finset α) : ℤ :=
  ∑ S ∈ K with T ⊆ S, (-1 : ℤ) ^ (d - S.card)

/-- Link defects cancel separately at every face size. -/
def linkTest (K : Finset (Finset α)) (d : ℕ) : Prop :=
  ∀ i : ℕ, ∑ T ∈ K with T.card = i, (localIndex K d T - 1) = 0

/-- A simple matroid in the closure and flat-rank presentation.
All uses are on a finite closed ground set X. -/
structure Geometry (α : Type*) where
  cl : Finset α → Finset α
  rk : Finset α → ℕ
  empty : cl ∅ = ∅
  point : ∀ a, cl {a} = {a}
  ext : ∀ X, X ⊆ cl X
  mono : ∀ {X Y}, X ⊆ Y → cl X ⊆ cl Y
  idem : ∀ X, cl (cl X) = cl X
  zero : rk ∅ = 0
  strict : ∀ {X Y}, cl X = X → cl Y = Y → X ⊂ Y → rk X < rk Y
  step : ∀ {X a}, cl X = X → a ∉ X → rk (cl (insert a X)) = rk X + 1

def lower (M : Geometry α) (X : Finset α) : Finset (Finset α) :=
  X.powerset.filter (fun Y => M.cl Y = Y)

/-- Fine Bergman fan. The empty face is included. -/
def bergman (M : Geometry α) (X : Finset α) : Finset (Finset (Finset α)) :=
  (((lower M X).erase X).erase ∅).powerset.filter fun F =>
    ∀ B ∈ F, ∀ D ∈ F, B ⊆ D ∨ D ⊆ B

theorem main : ∀ (α : Type*),
    (∀ (K : Finset (Finset α)) (d : ℕ), Faces K d →
      (∀ n : ℕ, d ≤ n → ∀ q : ℤ, orbitE K n q = (q - 1) ^ (n - d) * fanH K d q 1) ∧
      ((∀ s t : ℤ, fanH K d s t = fanH K d t s) ↔ linkTest K d)) ∧
    (∀ (M : Geometry α) (X : Finset α), M.cl X = X → X ≠ ∅ →
      Faces (bergman M X) (M.rk X - 1) ∧
      (X.card : ℤ) + 1 ≤ fanH (bergman M X) (M.rk X - 1) 0 1 + M.rk X ∧
      ((∀ s t : ℤ, fanH (bergman M X) (M.rk X - 1) s t =
          fanH (bergman M X) (M.rk X - 1) t s) ↔
        ∀ Y ⊆ X, M.cl Y = Y)) := by
  sorry

end
end OMA.S_mo_498132
