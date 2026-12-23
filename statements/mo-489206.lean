import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# MO 489206. A quiver Grassmannian identification

https://mathoverflow.net/questions/489206

These are quiver Grassmannians of a direct sum of thin interval-poset
representations. Write [l,r] for the vertex W_{r-l,l} (indices start at zero).
Take the poset of nonsingleton intervals of the path, with arrows for containment.
For each block t use the thin representation supported on intervals containing t,
with identity maps there. Take a_t copies. The resulting space at [l,r] is the
coordinate block sum B[l,r], the maps are inclusions, and the desired dimension
is the sum over l ≤ t < r. Comparable arrows merely include composites of the
arrows in the original diagram.

We identify the two incidence loci inside the same product of Grassmannians,
including their families in split frames over arbitrary commutative rings.
Frames are a local presentation: over any local base ring a Grassmannian
point is a free direct summand of the given rank. The comparison simply pads
the blocked coordinates with zeros, and its inverse deletes these zeros. In
particular these formulas are regular on the Grassmannian charts and apply
over nonreduced bases as well. Neither coefficient-field point counts nor a
comparison restricted to the dense graph locus is needed.
-/
namespace OMA.S_mo_489206
variable {n : ℕ}
structure Node (n : ℕ) where
  l : Fin n
  r : Fin n
  lt : l < r

def Arrow (i j : Node n) := j.l ≤ i.l ∧ i.r ≤ j.r
def size (a : Fin n → ℕ) (i : Node n) :=
  ∑ t : Fin n, if i.l ≤ t ∧ t < i.r then a t else 0

variable (R : Type) [CommRing R] (a : Fin n → ℕ)
abbrev V := (t : Fin n) → Fin (a t) → R

def block (i : Node n) : Submodule R (V R a) where
  carrier := {x | ∀ t, ¬ (i.l ≤ t ∧ t ≤ i.r) → x t = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy t h
    exact (congrArg₂ (· + ·) (hx t h) (hy t h)).trans (zero_add 0)
  smul_mem' := by
    intro c x hx t h
    exact (congrArg (c • ·) (hx t h)).trans (smul_zero c)

def Frame {M : Type} [AddCommGroup M] [Module R M] (d : ℕ) (W : Submodule R M) : Prop :=
  ∃ (u : (Fin d → R) →ₗ[R] M) (q : M →ₗ[R] (Fin d → R)),
    (∀ x, q (u x) = x) ∧ ∀ y, y ∈ W ↔ ∃ x, u x = y

def ArrayLocus (W : Node n → Submodule R (V R a)) : Prop :=
  (∀ i, Frame R (size a i) (W i)) ∧
  (∀ i j, Arrow i j → W i ≤ W j) ∧
  (∀ i, i.l.val = 0 → ∀ x ∈ W i, ∀ t, i.r < t → x t = 0) ∧
  (∀ i, i.r.val + 1 = n → ∀ x ∈ W i, ∀ t, t < i.l → x t = 0)

noncomputable def arrowMap {i j : Node n} (h : Arrow i j) : block R a i →ₗ[R] block R a j :=
  Submodule.inclusion (fun _ hx t ht =>
    hx t (fun hi => ht ⟨h.1.trans hi.1,hi.2.trans h.2⟩))

abbrev Diagram := (i : Node n) → Submodule R (block R a i)

def QuiverGrass (U : Diagram R a) : Prop :=
  (∀ i, Frame R (size a i) (U i)) ∧
  ∀ i j (h : Arrow i j) x, x ∈ U i → arrowMap R a h x ∈ U j

noncomputable def ambient (U : Diagram R a) (i : Node n) := (U i).map (block R a i).subtype

theorem main : ∀ {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ),
    (∀ U : Diagram R a, QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U)) ∧
    (∀ W, ArrayLocus R a W → ∃! U : Diagram R a, QuiverGrass R a U ∧ ambient R a U = W) := by
  sorry
end OMA.S_mo_489206
