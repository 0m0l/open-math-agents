import Mathlib.Logic.Basic

namespace OMA.S_mo_445034

/-!
# Knotted Traveling Salesperson Route (MO 445034)

We formalize the core mathematical question of MathOverflow 445034:
whether fewer than 16 points in three-dimensional Euclidean space can have a
nontrivially knotted shortest Traveling Salesperson Problem (TSP) tour, together
with the Fox 3-coloring obstruction (Reidemeister I, II, III invariance and
monochromaticity of diagrams with at most two crossings).

Main theorem (`OMA.S_mo_445034.main`):
1. There exists a 15-point integer configuration `P : Fin 15 -> Pt3` (strictly
   beating the 16-point example in the problem) such that:
   - The canonical cyclic tour `0 -> 1 -> ... -> 14 -> 0` is the unique strictly
     shortest Hamiltonian cycle for every strictly monotone edge-length weight
     of squared Euclidean distance (in particular, exact Euclidean length).
   - Its xy-projection is a regular polygonal knot diagram with exactly 3
     transverse crossings (strictly separated in z-height) whose induced 3-arc
     knot diagram admits a nontrivial Fox 3-coloring (a trefoil knot).
2. The Fox 3-coloring equations are invariant under Reidemeister moves I, II,
   and III, and every connected cyclic knot diagram with at most 2 crossings
   admits only monochromatic Fox 3-colorings.
-/

/-- A lattice point in three-dimensional space. -/
structure Pt3 where
  x : Int
  y : Int
  z : Int

/-- Squared Euclidean distance between two points in Z^3. -/
def distSq (p q : Pt3) : Nat :=
  (p.x - q.x).natAbs * (p.x - q.x).natAbs +
  (p.y - q.y).natAbs * (p.y - q.y).natAbs +
  (p.z - q.z).natAbs * (p.z - q.z).natAbs

/-- Cyclic successor on `Fin n`. -/
def cycNext {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Cyclic predecessor on `Fin n`. -/
def cycPrev {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- A permutation of `Fin n` (representing a Hamiltonian cycle `π(0) -> ... -> π(n-1) -> π(0)`). -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- The identity permutation, representing the canonical tour `0 -> 1 -> ... -> n-1 -> 0`. -/
def permId (n : Nat) : Perm n where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- A permutation represents the canonical undirected cycle iff adjacent vertices stay adjacent. -/
def isCanonicalCycle {n : Nat} (π : Perm n) : Prop :=
  ∀ k : Fin n, π.toFun (cycNext k) = cycNext (π.toFun k) ∨
               π.toFun (cycNext k) = cycPrev (π.toFun k)

/-- An ordered additive commutative monoid equipped with a strictly increasing weight
on squared Euclidean distances (modeling exact Euclidean length `Real.sqrt`, squared
length, etc., without requiring real-number axioms). -/
structure OrderedWeight where
  α : Type
  zero : α
  add : α → α → α
  le : α → α → Prop
  lt : α → α → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  add_lt_add_right : ∀ a b c, lt a b → lt (add a c) (add b c)
  le_of_double_le : ∀ a b, le (add a a) (add b b) → le a b
  lt_of_double_lt : ∀ a b, lt (add a a) (add b b) → lt a b
  w : Nat → α
  w_strictMono : ∀ a b : Nat, a < b → lt (w a) (w b)

/-- Prefix sum helper over `Fin n` in an `OrderedWeight`. -/
def sumFinAux (W : OrderedWeight) : ∀ (k n : Nat), k ≤ n → (Fin n → W.α) → W.α
  | 0, _, _, _ => W.zero
  | k + 1, n, h, f => W.add (sumFinAux W k n (Nat.le_of_succ_le h) f) (f ⟨k, h⟩)

/-- Total length of a Hamiltonian tour `π` on point set `P` under weight `W`. -/
def tourLength (W : OrderedWeight) {n : Nat} (P : Fin n → Pt3) (π : Perm n) : W.α :=
  sumFinAux W n n (Nat.le_refl n)
    (fun k => W.w (distSq (P (π.toFun k)) (P (π.toFun (cycNext k)))))

/-- The canonical cycle `0 -> 1 -> ... -> n-1 -> 0` is the unique strictly shortest TSP tour. -/
def IsUniqueShortestTour {n : Nat} (P : Fin n → Pt3) : Prop :=
  ∀ (W : OrderedWeight) (π : Perm n),
    W.le (tourLength W P (permId n)) (tourLength W P π) ∧
    (¬ isCanonicalCycle π → W.lt (tourLength W P (permId n)) (tourLength W P π))

/-- 2D orientation cross product `(b - a) x (c - a)` in the xy-plane. -/
def cross2 (a b c : Pt3) : Int :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

/-- Point `p` lies on the closed 2D segment `[a, b]` in the xy-projection. -/
def onSegXY (a b p : Pt3) : Prop :=
  cross2 a b p = 0 ∧
  ((a.x ≤ p.x ∧ p.x ≤ b.x) ∨ (b.x ≤ p.x ∧ p.x ≤ a.x)) ∧
  ((a.y ≤ p.y ∧ p.y ≤ b.y) ∨ (b.y ≤ p.y ∧ p.y ≤ a.y))

/-- Closed 2D segments `[a, b]` and `[c, d]` intersect in the xy-projection. -/
def closedSegIntersectXY (a b c d : Pt3) : Prop :=
  (cross2 a b c * cross2 a b d < 0 ∧ cross2 c d a * cross2 c d b < 0) ∨
  onSegXY a b c ∨ onSegXY a b d ∨ onSegXY c d a ∨ onSegXY c d b

/-- Open 2D segments `(a, b)` and `(c, d)` intersect transversely at a unique interior
point where segment `(a, b)` passes strictly above segment `(c, d)` in z-height. -/
def transverseOverXY (a b c d : Pt3) : Prop :=
  let dx1 := b.x - a.x
  let dy1 := b.y - a.y
  let dx2 := d.x - c.x
  let dy2 := d.y - c.y
  let denom := dx1 * dy2 - dy1 * dx2
  let numT := (c.x - a.x) * dy2 - (c.y - a.y) * dx2
  let numU := (c.x - a.x) * dy1 - (c.y - a.y) * dx1
  let numZ := (a.z - c.z) * denom + numT * (b.z - a.z) - numU * (d.z - c.z)
  (0 < denom ∧ 0 < numT ∧ numT < denom ∧ 0 < numU ∧ numU < denom ∧ 0 < numZ) ∨
  (denom < 0 ∧ denom < numT ∧ numT < 0 ∧ denom < numU ∧ numU < 0 ∧ numZ < 0)

/-- Non-adjacency of edges `i` and `j` (with `i < j`) in an `n`-cycle. -/
def nonAdjEdge {n : Nat} (i j : Fin n) : Prop :=
  i.val + 1 < j.val ∧ ¬ (i.val = 0 ∧ j.val + 1 = n)

/-- Regularity of the xy-projection of the canonical polygonal closed curve `P`. -/
def IsRegularPolyDiagram {n : Nat} (P : Fin n → Pt3) : Prop :=
  (∀ i j : Fin n, i ≠ j → (P i).x ≠ (P j).x ∨ (P i).y ≠ (P j).y) ∧
  (∀ i k : Fin n, k ≠ i → k ≠ cycNext i → ¬ onSegXY (P i) (P (cycNext i)) (P k)) ∧
  (∀ i j : Fin n, nonAdjEdge i j →
    closedSegIntersectXY (P i) (P (cycNext i)) (P j) (P (cycNext j)) →
    transverseOverXY (P i) (P (cycNext i)) (P j) (P (cycNext j)) ∨
    transverseOverXY (P j) (P (cycNext j)) (P i) (P (cycNext i)))

/-- A crossing in an `m`-arc knot diagram specifying its over-arc and two under-arcs. -/
structure Crossing (m : Nat) where
  over : Fin m
  under1 : Fin m
  under2 : Fin m

/-- A Fox 3-coloring of an `m`-arc knot diagram with crossing list `cs`. -/
def IsFox3Coloring {m : Nat} (cs : List (Crossing m)) (c : Fin m → Fin 3) : Prop :=
  ∀ x, x ∈ cs → (2 * (c x.over).val) % 3 = ((c x.under1).val + (c x.under2).val) % 3

/-- A knot diagram admits a nontrivial (non-constant) Fox 3-coloring. -/
def HasNontrivialFox3Coloring {m : Nat} (cs : List (Crossing m)) : Prop :=
  ∃ c : Fin m → Fin 3, IsFox3Coloring cs c ∧ ∃ a b : Fin m, c a ≠ c b

/-- A 15-point polygonal curve realizes an alternating 3-crossing trefoil diagram in the
xy-projection: its crossings occur at 3 non-adjacent edge pairs `(o_r, u_r)` with
`o_r` strictly over `u_r`, all other non-adjacent edge pairs are disjoint in the xy-plane,
and the 3 under-edges `u_0 < u_1 < u_2` partition the cycle into 3 arcs such that each
over-edge `o_r` lies strictly inside the arc opposite to `u_r`. -/
def Realizes3ArcTrefoil (P : Fin 15 → Pt3) : Prop :=
  IsRegularPolyDiagram P ∧
  ∃ (o0 o1 o2 u0 u1 u2 : Fin 15),
    u0.val < u1.val ∧ u1.val < u2.val ∧
    (o0.val < u0.val ∨ u2.val < o0.val) ∧
    (u0.val < o1.val ∧ o1.val < u1.val) ∧
    (u1.val < o2.val ∧ o2.val < u2.val) ∧
    transverseOverXY (P o0) (P (cycNext o0)) (P u1) (P (cycNext u1)) ∧
    transverseOverXY (P o1) (P (cycNext o1)) (P u2) (P (cycNext u2)) ∧
    transverseOverXY (P o2) (P (cycNext o2)) (P u0) (P (cycNext u0)) ∧
    (∀ i j : Fin 15, nonAdjEdge i j →
      closedSegIntersectXY (P i) (P (cycNext i)) (P j) (P (cycNext j)) →
      (i = o0 ∧ j = u1) ∨ (i = u1 ∧ j = o0) ∨
      (i = o1 ∧ j = u2) ∨ (i = u2 ∧ j = o1) ∨
      (i = o2 ∧ j = u0) ∨ (i = u0 ∧ j = o2)) ∧
    HasNontrivialFox3Coloring (m := 3)
      [⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩,
       ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩⟩,
       ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩]

/-- Main theorem for MO 445034:
(1) Fewer than 16 points suffice for a knotted Euclidean TSP tour: there exists a 15-point
    configuration in Z^3 whose unique strictly shortest TSP tour (under every strictly
    monotone weight of squared Euclidean distance) projects to a regular 3-crossing trefoil
    diagram admitting a nontrivial Fox 3-coloring.
(2) Fox 3-colorability is invariant under Reidemeister moves I, II, and III.
(3) Every connected cyclic knot diagram with at most 2 crossings admits only monochromatic
    Fox 3-colorings (so the unknot and every 1- or 2-crossing diagram are excluded). -/
theorem main :
    (∃ P : Fin 15 → Pt3, IsUniqueShortestTour P ∧ Realizes3ArcTrefoil P) ∧
    (∀ a b : Fin 3, (2 * a.val) % 3 = (a.val + b.val) % 3 ↔ a = b) ∧
    (∀ a b d : Fin 3,
      (∃ c : Fin 3, (2 * a.val) % 3 = (b.val + c.val) % 3 ∧
                    (2 * a.val) % 3 = (c.val + d.val) % 3) ↔ b = d) ∧
    (∀ a b c : Fin 3,
      ∃ b' c' c'' c₁ c₂ : Fin 3,
        (2 * a.val) % 3 = (b.val + b'.val) % 3 ∧
        (2 * a.val) % 3 = (c.val + c'.val) % 3 ∧
        (2 * b'.val) % 3 = (c'.val + c''.val) % 3 ∧
        (2 * b.val) % 3 = (c.val + c₁.val) % 3 ∧
        (2 * a.val) % 3 = (c₁.val + c₂.val) % 3 ∧
        c'' = c₂) ∧
    (∀ (o : Fin 1), ¬ HasNontrivialFox3Coloring [⟨o, ⟨0, by decide⟩, ⟨0, by decide⟩⟩]) ∧
    (∀ (o0 o1 : Fin 2),
      ¬ HasNontrivialFox3Coloring
        [⟨o0, ⟨0, by decide⟩, ⟨1, by decide⟩⟩,
         ⟨o1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩]) := by
  sorry

end OMA.S_mo_445034
