import Mathlib

/-!
# The weakly embedded cone complex does not determine Dⁿ (MO 244041)

Use the Hirzebruch surfaces, with rays (1,0), (0,1), (-1,k), (0,-1)
in cyclic order. Keep only the second invariant divisor D as boundary:
the open set is the surface minus D, not just the torus. The surface
is smooth and complete (we check the determinants and coverage). It is
rational, with degree identifying CH₀ with ℤ. The pair is smooth with one
smooth boundary component, hence toroidal without self-intersections.

Here are the standard toric dictionary entries used in the calculation.
A unit on the open set restricts on the dense torus to a scalar times
a character. Its character m must pair to zero with the three rays that
remain in the open set. The weak embedding has target dual to this group
of characters. The extended cone complex has a single extended ray, with
the piecewise linear function of D given by slope one (using orders).
Thus the group and the slope encode all variable input to the question.

For the intersection vector J of D with the four invariant curves, the
two neighbours meet transversally once and the opposite curve is disjoint.
A principal character divisor pairs to zero with D. We solve these equations
for J, including the self-intersection, and exhibit equal weak cone data
with unequal answers. The equations use the complete auxiliary toric fan,
which is *not* available from the one-boundary cone complex.

Moreover no effective divisor linearly equivalent to D can meet D properly
for k positive: its intersection would be a sum of nonnegative local
multiplicities. This last observation concerns effective moving divisors.
The impossibility of a rule from the given cone data applies regardless
of whether signed moving representatives are allowed.
-/

namespace OMA.S_mo_244041

abbrev L := ℤ × ℤ

def ray (k : ℤ) : Fin 4 → L := ![(1,0), (0,1), (-1,k), (0,-1)]

def det2 (v w : L) := v.1*w.2 - v.2*w.1

def pair (m v : L) := m.1*v.1 + m.2*v.2

def weakData (k : ℤ) : Set L × ℤ :=
  ({m | ∀ i : Fin 4, i ≠ 1 → pair m (ray k i) = 0}, 1)

def intersects (k : ℤ) (J : Fin 4 → ℤ) : Prop :=
  J 0 = 1 ∧ J 2 = 1 ∧ J 3 = 0 ∧
    ∀ m : L, (∑ i, pair m (ray k i) * J i) = 0

theorem main :
    (∀ k : ℤ,
      (∀ i, det2 (ray k i) (ray k (i+1)) = 1) ∧
      (∀ x y : ℝ, ∃ (i : Fin 4) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧
        x = u * (ray k i).1 + v * (ray k (i+1)).1 ∧
        y = u * (ray k i).2 + v * (ray k (i+1)).2) ∧
      weakData k = ({(0,0)},1) ∧
      (∀ J, intersects k J ↔ J = ![1,-k,1,0]) ∧
      (∀ J, intersects k J → 0 < k →
        ∀ (n : ℕ) (m : Fin n → ℕ), J 1 ≠ (∑ i, (m i : ℤ)))) ∧
    (¬ ∃ rule : (Set L × ℤ) → ℤ,
      ∀ (k : ℤ), 0 < k → ∀ J, intersects k J → rule (weakData k) = J 1) := by
  sorry

end OMA.S_mo_244041
