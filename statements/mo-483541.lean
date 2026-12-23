import Mathlib

/-!
Source: https://mathoverflow.net/questions/483541

For positive genus and no initial markings, is the map from the universal
semistable curve to the stack of once-marked semistable curves an embedding?
At a smooth point the map marks the point in place. At a node it inserts a
projective line joining the two branches and marks a smooth point on that line.

We state a geometric-point obstruction over ℂ for each positive genus. An
embedding of stacks is injective on isomorphism classes of geometric points:
the fiber product over a common image has at most one geometric point up to
isomorphism. The two input curves below have different numbers of irreducible
components and thus cannot be isomorphic, even without their chosen points.
Their outputs have identical branch identifications and identical markings.

We use normalized gluing coordinates for curves whose normalized components
are projective lines. A node is a pair of distinct branch points. The full
coordinates of the branch points are retained. Gluing the pairs on the disjoint
union of the projective lines gives the proper nodal curve (Stacks Project,
Tags 0E35, 0C1H). The completed local ring at a glued point is the fiber product
of two formal power series rings over their common residue field, hence a node.
The normalization exact sequence subtracts one from the Euler characteristic
per node. Connectedness then gives arithmetic genus equal to the number of
nodes minus the number of components plus one. At least two branches on every
rational component suffice for unmarked semistability. The same condition still
suffices after adding a smooth marking.
-/

namespace OMA.S_mo_483541

/-- The component and projective coordinate of a point of the normalization.
    A finite coordinate is `some z`; `none` is infinity. -/
abbrev NormalPoint (r : ℕ) := Fin r × Option ℂ

/-- Each node is glued from the branches indexed by `false` and `true`. -/
abbrev Gluing (r : ℕ) (N : Type) := N × Bool → NormalPoint r

def Adjacent {r : ℕ} {N : Type} (C : Gluing r N) (i j : Fin r) : Prop :=
  ∃ e : N, ∃ b : Bool, (C (e, b)).1 = i ∧ (C (e, !b)).1 = j

def Semistable {r : ℕ} {N : Type} (C : Gluing r N) : Prop :=
  0 < r ∧ Function.Injective C ∧
    (∀ i j, Relation.ReflTransGen (Adjacent C) i j) ∧
    (∀ i : Fin r, ∃ a b : N × Bool, a ≠ b ∧ (C a).1 = i ∧ (C b).1 = i)

def genus {r : ℕ} {N : Type} [Fintype N] (_ : Gluing r N) : ℤ :=
  (Fintype.card N : ℤ) - r + 1

def IsSmooth {r : ℕ} {N : Type} (C : Gluing r N) (p : NormalPoint r) : Prop :=
  ∀ a, C a ≠ p

/-- Regard an old normalization point as a point in the enlarged normalization. -/
def oldPoint {r : ℕ} (p : NormalPoint r) : NormalPoint (r + 1) :=
  (p.1.castSucc, p.2)

/-- Insert a line at the node indexed by `none`. The two new nodes are indexed by
    `some none` and `none`. The line attaches at zero and infinity. -/
def insertBridge {r : ℕ} {N : Type} (C : Gluing r (Option N)) :
    Gluing (r + 1) (Option (Option N))
  | (some (some e), b) => oldPoint (C (some e, b))
  | (some none, false) => oldPoint (C (none, false))
  | (some none, true) => (Fin.last r, some 0)
  | (none, false) => oldPoint (C (none, true))
  | (none, true) => (Fin.last r, none)

/-- The marking on the inserted line. -/
def bridgeMark (r : ℕ) : NormalPoint (r + 1) := (Fin.last r, some 1)

/-- The two geometric points are the chosen node of `C` and the smooth bridge
    point of `D`. The two recipes for the map give the same marked curve. -/
theorem main : ∀ g : ℕ, 0 < g →
    ∃ (r m : ℕ) (C : Gluing r (Option (Fin m)))
      (D : Gluing (r + 1) (Option (Option (Fin m)))),
      Semistable C ∧ Semistable D ∧
      genus C = (g : ℤ) ∧ genus D = (g : ℤ) ∧
      ¬ Nonempty (Fin r ≃ Fin (r + 1)) ∧
      D = insertBridge C ∧ IsSmooth D (bridgeMark r) := by
  sorry

end OMA.S_mo_483541
