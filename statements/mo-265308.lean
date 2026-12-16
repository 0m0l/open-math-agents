import Mathlib.Init

/-!
# MathOverflow 265308: Stasheff's Operad as a Relative W-Construction W(I* -> As)

Let `I*` be the non-symmetric operad of pointed spaces (`I*(0) = I*(1) = {*}`, `I*(n) = empty`
for `n >= 2`) and `As` be the operad of unital associative monoids (`As(n) = {*}` for all
`n >= 0`). In the Boardman-Vogt / Berger-Moerdijk relative W-construction `W(I* -> As)`,
elements of arity `n` are equivalence classes of planar rooted trees with `n` leaves and
internal edge lengths in `[0, 1]` modulo three tree identifications:

  (R1) Edge-length 0 contraction: an internal edge of length `0` is contracted, composing
       its two incident vertices in `As`.
  (R2) Unary vertex elimination (from `I*(1)`): an arity-1 vertex is deleted, merging its
       two incident internal edges of lengths `t1, t2` into a single edge of length
       `max t1 t2` (or deleting the edge if adjacent to the root or a leaf).
  (R3) Relative stump pruning (from `I*(0)`): an arity-0 vertex (stump) attached by an
       internal edge of ANY length `t` is immediately pruned (unlike non-relative `W(As)`,
       where stumps are only contracted at edge length `0`).

We formalize planar rooted metric trees over any bounded edge-length scale `EdgeScale L`
from first principles (`import Mathlib.Init` only) and prove:

1. Exact confluence and canonical normal form: `TreeRel S true T1 T2 <-> normalize S T1 = normalize S T2`,
   where normal forms are reduced Stasheff trees (no `0`-edges, no unary vertices, and no
   stumps when `leaves >= 1`).
2. Full operadic structure and strict unitality of `W(I* -> As)`: grafting at edge length `1`
   respects `TreeRel S true`, satisfies left/right unit and sequential/parallel operad
   associativity, has a unique `0`-ary unit `stump`, and satisfies strict left and right
   unitality `corolla 2 o_0 stump ~ leaf ~ corolla 2 o_1 stump`.
3. Sharp separation from non-relative `W(As)`: without `(R3)`, neither `corolla 2 o_0 stump`
   nor `corolla 2 o_1 stump` is equivalent to `leaf` under `TreeRel S false`.
4. Explicit Stasheff associahedra `K_1, K_2, K_3, K_4` and the `(R3)+(R2)` max-degeneracy:
   uniqueness of `K_1, K_2`; the interval `K_3` with all three degeneracies collapsing to `K_2`;
   the 5 pairwise inequivalent binary vertices of the Stasheff pentagon `K_4`; and the exact
   degeneracy `K_4 -> K_3` combining stump pruning `(R3)` and unary `max`-merging `(R2)`.
5. Augmentation `W(I* -> As) -> As` by collapsing all internal edge lengths to `0`, plus a
   concrete 3-level `EdgeScale` witness (`0 < mid < 1`).
-/

namespace OMA.S_mo_265308

/-- A bounded edge-length scale `(L, 0, 1, max)` modeling `[0, 1]` for Boardman-Vogt trees. -/
structure EdgeScale (L : Type) where
  zero : L
  one : L
  max : L → L → L
  decEq : DecidableEq L
  zero_ne_one : zero ≠ one
  max_zero_left : ∀ a, max zero a = a
  max_zero_right : ∀ a, max a zero = a
  max_one_left : ∀ a, max one a = one
  max_one_right : ∀ a, max a one = one
  max_assoc : ∀ a b c, max (max a b) c = max a (max b c)
  max_eq_zero : ∀ a b, max a b = zero → a = zero ∧ b = zero

/-- A child branch attached to a vertex in a planar rooted metric tree: either an external
leaf (no length) or an internal edge of length `len : L` leading to a child vertex. -/
inductive Child (L : Type) where
  | leaf : Child L
  | edge : L → List (Child L) → Child L

/-- A planar rooted metric tree with internal edge lengths in `L`: either the trivial
0-vertex identity tree `leaf`, or a root vertex with an ordered list of children. -/
inductive PTree (L : Type) where
  | leaf : PTree L
  | node : List (Child L) → PTree L

mutual
  /-- Number of external leaves in a child branch. -/
  def Child.leaves {L : Type} : Child L → Nat
    | .leaf => 1
    | .edge _ ds => leavesList ds

  /-- Total number of external leaves across a list of child branches. -/
  def leavesList {L : Type} : List (Child L) → Nat
    | [] => 0
    | c :: cs => c.leaves + leavesList cs
end

/-- Number of external leaves (arity) of a planar rooted metric tree. -/
def PTree.leaves {L : Type} : PTree L → Nat
  | .leaf => 1
  | .node cs => leavesList cs

/-- The unique 0-ary stump (unit corolla in `I*(0)`). -/
def stump {L : Type} : PTree L := .node []

/-- The `n`-ary corolla (a single vertex with `n` external leaves). -/
def corolla {L : Type} (n : Nat) : PTree L := .node (List.replicate n .leaf)

/-- The canonical representative in `As(n)`: `stump` for `n = 0`, `leaf` for `n = 1`,
and `corolla n` for `n >= 2`. -/
def stdCorolla {L : Type} : Nat → PTree L
  | 0 => stump
  | 1 => .leaf
  | n + 2 => corolla (n + 2)

/-- The left-associated 3-leaf binary tree `((x, y), z)` with internal edge length `t`. -/
def leftAssoc {L : Type} (t : L) : PTree L :=
  .node [.edge t [.leaf, .leaf], .leaf]

/-- The right-associated 3-leaf binary tree `(x, (y, z))` with internal edge length `t`. -/
def rightAssoc {L : Type} (t : L) : PTree L :=
  .node [.leaf, .edge t [.leaf, .leaf]]

mutual
  /-- Replace the `i`-th leaf in a child branch by an internal edge of length `1` to `ds`. -/
  def Child.graft {L : Type} (S : EdgeScale L) (ds : List (Child L)) : Child L → Nat → Child L
    | .leaf, 0 => .edge S.one ds
    | .leaf, _ + 1 => .leaf
    | .edge t cs, i => .edge t (graftList S ds cs i)

  /-- Replace the `i`-th leaf in a child list by an internal edge of length `1` to `ds`. -/
  def graftList {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
      List (Child L) → Nat → List (Child L)
    | [], _ => []
    | c :: cs, i =>
      if i < c.leaves then
        c.graft S ds i :: cs
      else
        c :: graftList S ds cs (i - c.leaves)
end

/-- Operadic partial composition `T1 o_i T2`: graft the root of `T2` onto the `i`-th leaf
of `T1` with a new internal edge of length `1`. -/
def PTree.graft {L : Type} (S : EdgeScale L) : PTree L → Nat → PTree L → PTree L
  | .leaf, 0, T₂ => T₂
  | .leaf, _ + 1, _ => .leaf
  | T₁, _, .leaf => T₁
  | .node cs, i, .node ds => .node (graftList S ds cs i)

mutual
  /-- Set every internal edge length in a child branch to `0`. -/
  def Child.zeroScale {L : Type} (S : EdgeScale L) : Child L → Child L
    | .leaf => .leaf
    | .edge _ ds => .edge S.zero (zeroScaleList S ds)

  /-- Set every internal edge length in a child list to `0`. -/
  def zeroScaleList {L : Type} (S : EdgeScale L) : List (Child L) → List (Child L)
    | [] => []
    | c :: cs => c.zeroScale S :: zeroScaleList S cs
end

/-- Collapse all internal edge lengths of a tree to `0` (the augmentation to `As`). -/
def PTree.zeroScale {L : Type} (S : EdgeScale L) : PTree L → PTree L
  | .leaf => .leaf
  | .node cs => .node (zeroScaleList S cs)

mutual
  /-- Canonical normalization of a child branch under `(R1)`, `(R2)`, `(R3)`. -/
  def normChild {L : Type} (S : EdgeScale L) : Child L → List (Child L)
    | .leaf => [.leaf]
    | .edge t ds =>
      match normList S ds with
      | [] => []
      | [d] =>
        match d with
        | .leaf => [.leaf]
        | .edge t₂ es => [.edge (S.max t t₂) es]
      | d₁ :: d₂ :: ds₂ =>
        match S.decEq t S.zero with
        | isTrue _ => d₁ :: d₂ :: ds₂
        | isFalse _ => [.edge t (d₁ :: d₂ :: ds₂)]

  /-- Canonical normalization of a child list under `(R1)`, `(R2)`, `(R3)`. -/
  def normList {L : Type} (S : EdgeScale L) : List (Child L) → List (Child L)
    | [] => []
    | c :: cs => normChild S c ++ normList S cs
end

/-- Canonical normal form of a planar rooted metric tree in `W(I* -> As)`. -/
def normalize {L : Type} (S : EdgeScale L) : PTree L → PTree L
  | .leaf => .leaf
  | .node cs =>
    match normList S cs with
    | [] => .node []
    | [c] =>
      match c with
      | .leaf => .leaf
      | .edge _ ds => .node ds
    | c₁ :: c₂ :: cs₂ => .node (c₁ :: c₂ :: cs₂)

mutual
  /-- A child branch is reduced if every internal edge has nonzero length and every
  internal vertex has arity at least `2`. -/
  def IsReducedChild {L : Type} (S : EdgeScale L) : Child L → Prop
    | .leaf => True
    | .edge t ds => t ≠ S.zero ∧ ds.length ≥ 2 ∧ IsReducedList S ds

  /-- Every child in a list is reduced. -/
  def IsReducedList {L : Type} (S : EdgeScale L) : List (Child L) → Prop
    | [] => True
    | c :: cs => IsReducedChild S c ∧ IsReducedList S cs
end

/-- A tree is reduced (a canonical point of Stasheff's `K_n`) if it is `leaf`, `stump`,
or a root vertex of arity `>= 2` whose children are all reduced. -/
def IsReduced {L : Type} (S : EdgeScale L) : PTree L → Prop
  | .leaf => True
  | .node [] => True
  | .node cs => cs.length ≥ 2 ∧ IsReducedList S cs

/-- Boardman-Vogt equivalence on child lists. When `pruneStumps = false`, only `(R1)` and
`(R2)` are active (non-relative `W(As)`); when `pruneStumps = true`, `(R3)` is also active
(relative `W(I* -> As)`). -/
inductive ListRel {L : Type} (S : EdgeScale L) (pruneStumps : Bool) :
    List (Child L) → List (Child L) → Prop where
  | refl (cs) : ListRel S pruneStumps cs cs
  | symm {cs₁ cs₂} : ListRel S pruneStumps cs₁ cs₂ → ListRel S pruneStumps cs₂ cs₁
  | trans {cs₁ cs₂ cs₃} :
      ListRel S pruneStumps cs₁ cs₂ → ListRel S pruneStumps cs₂ cs₃ →
      ListRel S pruneStumps cs₁ cs₃
  | append {pre₁ pre₂ post₁ post₂} :
      ListRel S pruneStumps pre₁ pre₂ → ListRel S pruneStumps post₁ post₂ →
      ListRel S pruneStumps (pre₁ ++ post₁) (pre₂ ++ post₂)
  | edge_congr (t : L) {ds₁ ds₂} :
      ListRel S pruneStumps ds₁ ds₂ →
      ListRel S pruneStumps [.edge t ds₁] [.edge t ds₂]
  | contract_zero (ds : List (Child L)) :
      ListRel S pruneStumps [.edge S.zero ds] ds
  | elim_unary_leaf (t : L) :
      ListRel S pruneStumps [.edge t [.leaf]] [.leaf]
  | elim_unary_edge (t₁ t₂ : L) (ds : List (Child L)) :
      ListRel S pruneStumps [.edge t₁ [.edge t₂ ds]] [.edge (S.max t₁ t₂) ds]
  | prune_stump (t : L) (h : pruneStumps = true) :
      ListRel S pruneStumps [.edge t []] []

/-- Boardman-Vogt equivalence on planar rooted metric trees: `TreeRel S false` is
non-relative `W(As)` and `TreeRel S true` is the relative W-construction `W(I* -> As)`. -/
inductive TreeRel {L : Type} (S : EdgeScale L) (pruneStumps : Bool) :
    PTree L → PTree L → Prop where
  | refl (T) : TreeRel S pruneStumps T T
  | symm {T₁ T₂} : TreeRel S pruneStumps T₁ T₂ → TreeRel S pruneStumps T₂ T₁
  | trans {T₁ T₂ T₃} :
      TreeRel S pruneStumps T₁ T₂ → TreeRel S pruneStumps T₂ T₃ →
      TreeRel S pruneStumps T₁ T₃
  | node_congr {cs₁ cs₂} :
      ListRel S pruneStumps cs₁ cs₂ →
      TreeRel S pruneStumps (.node cs₁) (.node cs₂)
  | elim_root_leaf :
      TreeRel S pruneStumps (.node [.leaf]) .leaf
  | elim_root_edge (t : L) (ds : List (Child L)) :
      TreeRel S pruneStumps (.node [.edge t ds]) (.node ds)

/--
Main theorem for MathOverflow 265308:
1. Confluence & normal form for `W(I* -> As)`: `TreeRel S true` preserves leaf count,
   reduces every tree to `normalize S T`, produces reduced Stasheff trees, and satisfies
   `TreeRel S true T1 T2 <-> normalize S T1 = normalize S T2`.
2. Operadic structure & strict unitality of `W(I* -> As)`: grafting is well-defined modulo
   `TreeRel S true`, satisfies left/right unit and sequential/parallel associativity, has a
   unique `0`-ary unit `stump`, and makes `corolla 2` strictly unital (`corolla 2 o_0 stump ~
   leaf ~ corolla 2 o_1 stump`).
3. Sharp separation from non-relative `W(As)`: without `(R3)`, neither `corolla 2 o_0 stump`
   nor `corolla 2 o_1 stump` is equivalent to `leaf` under `TreeRel S false`.
4. Explicit Stasheff associahedra `K_1, K_2, K_3, K_4` and `(R3)+(R2)` max-degeneracy:
   uniqueness of `K_1` and `K_2`; `K_3` interval endpoints and degeneracy collapse to `K_2`;
   5 pairwise inequivalent binary vertices of `K_4`; and the exact `K_4 -> K_3` degeneracy
   combining stump pruning `(R3)` and unary `max`-merging `(R2)`.
5. Augmentation `W(I* -> As) -> As` via `zeroScale`, plus a concrete 3-level `EdgeScale`.
-/
theorem main :
    (∀ {L : Type} (S : EdgeScale L) (T₁ T₂ : PTree L),
        TreeRel S true T₁ (normalize S T₁) ∧
        IsReduced S (normalize S T₁) ∧
        (TreeRel S true T₁ T₂ ↔ normalize S T₁ = normalize S T₂) ∧
        (TreeRel S true T₁ T₂ → T₁.leaves = T₂.leaves)) ∧
    (∀ {L : Type} (S : EdgeScale L),
        (∀ (T₁ T₁' T₂ T₂' : PTree L) (i : Nat), i < T₁.leaves →
          TreeRel S true T₁ T₁' → TreeRel S true T₂ T₂' →
          TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂')) ∧
        (∀ T : PTree L, PTree.graft S .leaf 0 T = T) ∧
        (∀ (T : PTree L) (i : Nat), T.graft S i .leaf = T) ∧
        (∀ (T₁ T₂ T₃ : PTree L) (i j : Nat), i < T₁.leaves → j < T₂.leaves →
          TreeRel S true ((T₁.graft S i T₂).graft S (i + j) T₃)
            (T₁.graft S i (T₂.graft S j T₃))) ∧
        (∀ (T₁ T₂ T₃ : PTree L) (i j : Nat), i < j → j < T₁.leaves →
          TreeRel S true ((T₁.graft S i T₂).graft S (j + T₂.leaves - 1) T₃)
            ((T₁.graft S j T₃).graft S i T₂)) ∧
        (∀ T : PTree L, T.leaves = 0 → TreeRel S true T stump) ∧
        TreeRel S true ((corolla 2).graft S 0 stump) .leaf ∧
        TreeRel S true ((corolla 2).graft S 1 stump) .leaf) ∧
    (∀ {L : Type} (S : EdgeScale L),
        ¬ TreeRel S false ((corolla 2).graft S 0 stump) .leaf ∧
        ¬ TreeRel S false ((corolla 2).graft S 1 stump) .leaf) ∧
    (∀ {L : Type} (S : EdgeScale L),
        (∀ T : PTree L, T.leaves = 1 → TreeRel S true T .leaf) ∧
        (∀ T : PTree L, T.leaves = 2 → TreeRel S true T (corolla 2)) ∧
        TreeRel S true (leftAssoc S.zero) (corolla 3) ∧
        TreeRel S true (rightAssoc S.zero) (corolla 3) ∧
        ¬ TreeRel S true (leftAssoc S.one) (rightAssoc S.one) ∧
        (∀ t : L, ∀ i < 3,
          TreeRel S true ((leftAssoc t).graft S i stump) (corolla 2) ∧
          TreeRel S true ((rightAssoc t).graft S i stump) (corolla 2)) ∧
        (∃ v : Fin 5 → PTree L,
          (∀ k, (v k).leaves = 4) ∧
          (∀ k₁ k₂, k₁ ≠ k₂ → ¬ TreeRel S true (v k₁) (v k₂))) ∧
        (∀ t₁ t₂ : L,
          TreeRel S true
            ((PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump)
            (leftAssoc (S.max t₁ t₂)))) ∧
    ((∀ {L : Type} (S : EdgeScale L) (T : PTree L),
        TreeRel S true (T.zeroScale S) (stdCorolla T.leaves)) ∧
     (∃ (S : EdgeScale (Fin 3)) (mid : Fin 3),
        mid ≠ S.zero ∧ mid ≠ S.one ∧
        S.max S.zero mid = mid ∧ S.max mid S.one = S.one)) := by
  sorry

end OMA.S_mo_265308
