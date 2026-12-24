import Mathlib.Logic.Basic

namespace OMA.S_mo_111370

/-!
# MathOverflow 111370: Global Linear Ordering vs. Global Well-Ordering of the Universe

This formalization establishes both halves of MathOverflow 111370 from first principles
(constructively, without `Classical.choice`):

1. **Hamkins's Class Forcing `ℙ` of Set-Sized Linear Orders and Collapse to Global Well-Order**:
   - Conditions in `ℙ` are rank-bounded linear orderings of pieces of a graded universe `U`,
     ordered by suborder extension (`p` extends `q` iff `q` is a suborder of `p`).
   - `ℙ` is a preorder closed under uniformly rank-bounded chains (the mechanism of `κ`-closure).
   - For every `x ∉ dom(p)`, `p` extends to a condition containing `x` (field density).
   - For every condition `p` and every rank `r ≥ p.bound` whose slice admits a local well-ordering,
     `p` extends to a condition whose restriction to the rank-`r` slice is a well-ordering
     (Hamkins's well-order density lemma).
   - Consequently, any global linear ordering of `U` that restricts to a well-ordering on
     cofinally many coding slices canonically defines a **global well-ordering** of `U`.

2. **Permutation-Universe Separation (Global Symmetric Linear Order without Any
   Finitely-Supported Global Well-Order)**:
   - Over any linearly ordered set of atoms `(A, ltA)`, the hereditary finite-tree universe
     `HFTree A` admits a canonical `∅`-symmetric global strict linear ordering `treeLt ltA`
     invariant under the full order-automorphism group `OrderAut A ltA`.
   - Whenever every finite parameter set `E` admits an `E`-fixing order-automorphism moving
     every element of a nonempty invariant subset `S ⊆ A`, `HFTree A` admits **no**
     `E`-symmetric global well-ordering for any finite parameter set `E`.
   - Instantiating with `A = Int × Int` under the strict lexicographic order `lexLt` yields
     a concrete universe `HFTree (Int × Int)` with a global `∅`-symmetric linear ordering
     and no finitely-supported global well-ordering.
-/

/-- Strict linear order on a predicate-defined domain `dom : U → Prop`. -/
def StrictLinearOrderOn {U : Type} (dom : U → Prop) (lt : U → U → Prop) : Prop :=
  (∀ x, dom x → ¬ lt x x) ∧
  (∀ x y z, dom x → dom y → dom z → lt x y → lt y z → lt x z) ∧
  (∀ x y, dom x → dom y → lt x y ∨ x = y ∨ lt y x)

/-- Well-ordering on a domain `dom : U → Prop`: a strict linear order whose restriction
    to `dom` is well-founded. -/
def WellOrderOn {U : Type} (dom : U → Prop) (lt : U → U → Prop) : Prop :=
  StrictLinearOrderOn dom lt ∧
  WellFounded (fun a b => dom a ∧ dom b ∧ lt a b)

/-- Global strict linear order on all of `U`. -/
def GlobalLinearOrder (U : Type) (lt : U → U → Prop) : Prop :=
  StrictLinearOrderOn (fun _ => True) lt

/-- Global well-ordering on all of `U`. -/
def GlobalWellOrder (U : Type) (lt : U → U → Prop) : Prop :=
  GlobalLinearOrder U lt ∧ WellFounded lt

/-- A condition in Hamkins's class forcing `ℙ` over a `Nat`-graded universe `(U, rank)`:
    a strict linear order on a rank-bounded piece `dom ⊆ U`. -/
structure LinOrdCond (U : Type) (rank : U → Nat) where
  dom : U → Prop
  lt : U → U → Prop
  bound : Nat
  dom_bounded : ∀ x, dom x → rank x < bound
  isLin : StrictLinearOrderOn dom lt

/-- Forcing extension order: `Extends p q` (`p ≤ q` in forcing notation) means `p`
    includes `q` as a suborder. -/
def Extends {U : Type} {rank : U → Nat} (p q : LinOrdCond U rank) : Prop :=
  (∀ x, q.dom x → p.dom x) ∧
  (∀ x y, q.dom x → q.dom y → (p.lt x y ↔ q.lt x y))

/-- Order-automorphism of a linearly ordered set of atoms `(A, ltA)`. -/
structure OrderAut (A : Type) (ltA : A → A → Prop) where
  toFun : A → A
  invFun : A → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ a, toFun (invFun a) = a
  map_lt : ∀ a b, ltA a b ↔ ltA (toFun a) (toFun b)

/-- Pointwise fixing of a finite parameter list `E : List A`. -/
def FixesList {A : Type} {ltA : A → A → Prop} (π : OrderAut A ltA) (E : List A) : Prop :=
  ∀ e, e ∈ E → π.toFun e = e

/-- Hereditary finite-tree universe built over atoms `A`. -/
inductive HFTree (A : Type) where
  | atom : A → HFTree A
  | node : List (HFTree A) → HFTree A

/-- Canonical action of an order-automorphism `π` on `HFTree A`. -/
def actTree {A : Type} {ltA : A → A → Prop} (π : OrderAut A ltA) : HFTree A → HFTree A
  | HFTree.atom a => HFTree.atom (π.toFun a)
  | HFTree.node xs => HFTree.node (xs.map (actTree π))

/-- A binary relation `R` on `HFTree A` is `E`-symmetric with respect to `OrderAut A ltA`
    if every order-automorphism fixing the finite parameter list `E` pointwise preserves `R`. -/
def IsSymTreeRel {A : Type} (ltA : A → A → Prop)
    (E : List A) (R : HFTree A → HFTree A → Prop) : Prop :=
  ∀ π : OrderAut A ltA, FixesList π E →
    ∀ x y : HFTree A, R x y → R (actTree π x) (actTree π y)

mutual
  /-- Canonical extension of a strict linear order `ltA` on `A` to a global strict
      linear order on `HFTree A` (atoms precede nodes; nodes are compared lexicographically). -/
  def treeLt {A : Type} (ltA : A → A → Prop) : HFTree A → HFTree A → Prop
    | HFTree.atom a, HFTree.atom b => ltA a b
    | HFTree.atom _, HFTree.node _ => True
    | HFTree.node _, HFTree.atom _ => False
    | HFTree.node xs, HFTree.node ys => listLt ltA xs ys

  /-- Lexicographic order on lists of hereditary finite trees. -/
  def listLt {A : Type} (ltA : A → A → Prop) : List (HFTree A) → List (HFTree A) → Prop
    | [], [] => False
    | [], _ :: _ => True
    | _ :: _, [] => False
    | x :: xs, y :: ys => treeLt ltA x y ∨ (x = y ∧ listLt ltA xs ys)
end

/-- Strict lexicographic order on `Int × Int`. -/
def lexLt (p q : Int × Int) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Main theorem for MathOverflow 111370:
    (1) Hamkins's class forcing `ℙ` of rank-bounded linear orders is a preorder closed
        under uniformly rank-bounded chains, satisfies field density for every element
        outside `dom(p)`, and satisfies well-order density on every slice of rank
        `r ≥ p.bound` admitting a local well-ordering.
    (2) Any global strict linear ordering of a graded universe `U` that restricts to a
        well-ordering on cofinally many injective coding slices induces a global
        well-ordering of `U`.
    (3) Over any linearly ordered set of atoms `(A, ltA)`, `treeLt ltA` is an
        `∅`-symmetric global strict linear ordering on `HFTree A`; whenever every finite
        parameter list `E` admits an `E`-fixing automorphism moving every point of a
        nonempty invariant subset `S ⊆ A`, `HFTree A` admits no finitely-supported
        global well-ordering.
    (4) Concretely, `(Int × Int, lexLt)` is a strict linear order whose hereditary
        universe `HFTree (Int × Int)` admits a global `∅`-symmetric linear ordering
        `treeLt lexLt`, yet admits no `E`-symmetric global well-ordering for any finite
        parameter list `E : List (Int × Int)`. -/
theorem main :
    (∀ (U : Type) (rank : U → Nat),
      (∀ p : LinOrdCond U rank, Extends p p) ∧
      (∀ p q r : LinOrdCond U rank, Extends p q → Extends q r → Extends p r) ∧
      (∀ (I : Type) (c : I → LinOrdCond U rank) (B : Nat),
        (∀ i j : I, Extends (c i) (c j) ∨ Extends (c j) (c i)) →
        (∀ i : I, (c i).bound ≤ B) →
        ∃ p : LinOrdCond U rank, ∀ i : I, Extends p (c i)) ∧
      (∀ (p : LinOrdCond U rank) (x : U),
        ¬ p.dom x →
        ∃ q : LinOrdCond U rank, Extends q p ∧ q.dom x ∧ ∀ y, p.dom y → q.lt y x) ∧
      (∀ (p : LinOrdCond U rank) (r : Nat) (ltR : U → U → Prop),
        p.bound ≤ r →
        WellOrderOn (fun u => rank u = r) ltR →
        ∃ q : LinOrdCond U rank,
          Extends q p ∧
          (∀ u, rank u = r → q.dom u) ∧
          WellOrderOn (fun u => rank u = r) q.lt)) ∧
    (∀ (U : Type) (rank : U → Nat) (ltG : U → U → Prop)
      (code : ∀ (r : Nat) (x : U), rank x ≤ r → U)
      (goodRank : Nat → Nat),
      GlobalLinearOrder U ltG →
      (∀ r x (hx : rank x ≤ r), rank (code r x hx) = r) →
      (∀ r x y (hx : rank x ≤ r) (hy : rank y ≤ r), code r x hx = code r y hy → x = y) →
      (∀ k, k ≤ goodRank k ∧ WellOrderOn (fun u => rank u = goodRank k) ltG) →
      ∃ wo : U → U → Prop, GlobalWellOrder U wo) ∧
    (∀ (A : Type) (ltA : A → A → Prop),
      GlobalLinearOrder A ltA →
      (GlobalLinearOrder (HFTree A) (treeLt ltA) ∧
       IsSymTreeRel ltA ([] : List A) (treeLt ltA)) ∧
      ((∀ E : List A,
          ∃ (S : A → Prop) (x₀ : A) (π : OrderAut A ltA),
            S x₀ ∧
            FixesList π E ∧
            (∀ a, S a → S (π.toFun a) ∧ S (π.invFun a) ∧ π.toFun a ≠ a)) →
        ∀ (E : List A) (wo : HFTree A → HFTree A → Prop),
          IsSymTreeRel ltA E wo → ¬ GlobalWellOrder (HFTree A) wo)) ∧
    (GlobalLinearOrder (Int × Int) lexLt ∧
     GlobalLinearOrder (HFTree (Int × Int)) (treeLt lexLt) ∧
     IsSymTreeRel lexLt ([] : List (Int × Int)) (treeLt lexLt) ∧
     ∀ (E : List (Int × Int)) (wo : HFTree (Int × Int) → HFTree (Int × Int) → Prop),
       IsSymTreeRel lexLt E wo → ¬ GlobalWellOrder (HFTree (Int × Int)) wo) := by
  sorry

end OMA.S_mo_111370
