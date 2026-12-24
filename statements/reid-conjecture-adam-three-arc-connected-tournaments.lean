import Mathlib

/-!
# Reid's conjecture: Ádám's conjecture for 3-arc-connected, not 4-arc-connected tournaments

Source: https://scholarworks.lib.csusb.edu/etd/337 (C. D. Salas, Ádám's Conjecture and Arc Reversal
Problems, M.A. thesis, CSU San Bernardino, 2016: the conjecture of K. B. Reid [Rei84] in the abstract,
Section 4.4 and Chapter 5; Ádám's conjecture is Conjecture 2.2, k-arc-connected is defined after the
proof of Theorem 2.10). [Rei84]: K. B. Reid, Monochromatic reachability, complementary cycles, and
single arc reversals in tournaments, Graph Theory Singapore 1983, Lecture Notes in Math. 1073,
Springer, 1984, 11-21.

Ádám's conjecture (Conjecture 2.2 of the source): for every digraph D containing a directed cycle there
is an arc ⟨x, y⟩ of D whose reversal decreases the total number of cycles in D. K. B. Reid conjectured
that Ádám's conjecture is true for tournaments that are 3-arc-connected but not 4-arc-connected. (Reid
proved it for tournaments that are 2-arc-connected but not 3-arc-connected, Theorem 2.10; the source
proves one subcase of the conjecture, Theorem 4.12, and says in Chapter 5 that the question remains
open.)

Definitions in the source: a digraph has a finite nonempty vertex set and, here, no loops or parallel
arcs. A tournament is a digraph with exactly one arc between every pair of distinct vertices. A
digraph is strongly connected if for all vertices x, y there are both an x-y path and a y-x path. A
strongly connected tournament T is k-arc-connected if the reversal of fewer than k arcs of T results
in a strongly connected tournament. A cycle is a digraph with vertices v_1, ..., v_n, the arcs from
v_i to v_(i+1) for i = 1, ..., n - 1 and the closing arc from v_n to v_1 (written v_1 v_n in the
source); the number of cycles of D is the number of its cycle subdigraphs. Reversing the arc ⟨x, y⟩
replaces it by ⟨y, x⟩.

Conventions:
- A tournament on n vertices is a relation adj on Fin n that is irreflexive and, for distinct i and j,
  has exactly one of adj i j and adj j i. The definitions cycles and reverse are copied unchanged from
  statements/opg-adams-conjecture.lean (Ádám's conjecture for tournaments), so this is a special case
  of that statement.
- Strongly connected (IsStronglyConnected): for all x, y, Relation.ReflTransGen adj x y, i.e. a
  directed path from x to y (both directions, as x and y range over all vertices).
- k-arc-connected (IsArcConnected adj k) follows the source: adj is strongly connected and for every
  finite set F of arcs of adj with F.card < k, reversing all arcs of F (reverseArcs) gives a strongly
  connected tournament. The hypotheses are IsArcConnected adj 3 and not IsArcConnected adj 4. This
  agrees with the removal definition used on the problem page (strongly connected after deleting any
  two arcs, not after deleting some three): both say that at least 3 arcs leave every nonempty proper
  vertex set and exactly 3 leave some such set.
- A directed cycle is identified with its arc set: a duplicate-free list l of at least 3 vertices such
  that every pair of l.zip (l.rotate 1) is an arc. Rotations of l give the same arc set, so each cycle
  is counted once, not once per starting vertex. The number of cycles is the Set.ncard of the set of
  these arc sets, a finite set, so ncard is the true count. A tournament, also after reversing an arc,
  has no loops and no 2-cycles, so the length bound 3 loses nothing.
- reverse adj a b reverses the single arc a → b. The conclusion asks for an arc a → b whose reversal
  strictly decreases the number of cycles.
- Ádám's hypothesis that the digraph has a cycle is not written, as it follows: the hypotheses force
  n ≥ 2 (for n ≤ 1 there are no arcs and adj is 4-arc-connected) and strong connectivity, so there is
  a cycle. Likewise the source's nonempty vertex set needs no extra hypothesis.
- The problem asks to prove or disprove the conjecture; main states the conjecture itself.

Not stated here: Reid's remark (Section 4.4) that the method might extend to k-arc-connected tournaments
that are not (k + 1)-arc-connected, for other values of k.

Credit: @cenyejinxi
-/

namespace OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

/-- The arc sets of the directed cycles (of length at least 3) of the digraph `adj` on `Fin n`. -/
def cycles {n : ℕ} (adj : Fin n → Fin n → Prop) : Set (Finset (Fin n × Fin n)) :=
  {C | ∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
    (∀ p ∈ l.zip (l.rotate 1), adj p.1 p.2) ∧ C = (l.zip (l.rotate 1)).toFinset}

/-- Reversal of the arc `a → b`. -/
def reverse {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n) : Fin n → Fin n → Prop :=
  fun x y => (adj x y ∧ ¬ (x = a ∧ y = b)) ∨ (x = b ∧ y = a)

/-- Reversal of every arc in `F`: each arc `x → y` of `adj` with `(x, y) ∈ F` becomes `y → x`
(pairs of `F` that are not arcs change nothing). -/
def reverseArcs {n : ℕ} (adj : Fin n → Fin n → Prop) (F : Finset (Fin n × Fin n)) :
    Fin n → Fin n → Prop :=
  fun x y => (adj x y ∧ (x, y) ∉ F) ∨ (adj y x ∧ (y, x) ∈ F)

/-- Strongly connected: every vertex reaches every vertex along a directed path. -/
def IsStronglyConnected {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  ∀ x y, Relation.ReflTransGen adj x y

/-- The source's definition: a strongly connected tournament is `k`-arc-connected if the reversal of
fewer than `k` of its arcs results in a strongly connected tournament. -/
def IsArcConnected {n : ℕ} (adj : Fin n → Fin n → Prop) (k : ℕ) : Prop :=
  IsStronglyConnected adj ∧
    ∀ F : Finset (Fin n × Fin n), (∀ p ∈ F, adj p.1 p.2) → F.card < k →
      IsStronglyConnected (reverseArcs adj F)

/-- Reid's conjecture: every tournament that is 3-arc-connected but not 4-arc-connected has an arc
whose reversal decreases the number of directed cycles. -/
theorem main : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    IsArcConnected adj 3 → ¬ IsArcConnected adj 4 →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  sorry

end OMA.S_reid_conjecture_adam_three_arc_connected_tournaments
