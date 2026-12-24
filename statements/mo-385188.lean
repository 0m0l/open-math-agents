import Mathlib.Order.Defs.LinearOrder

/-!
# Automorphism of the Easton support class product forcing fixing a condition and a name

Source: https://mathoverflow.net/questions/385188 (CC BY-SA 4.0).

Let `P` be the Easton support class product forcing adding a Cohen subset at every
regular cardinal, and consider `P × P`. Given a condition `p ∈ P × P` and a
`P × P`-name `a`, we ask for an order-automorphism `π` of `P × P` that fixes `p`
and `a` while moving the first factor so that the set of conditions forcing the
first factor and its `π`-image to disagree is dense.

We model the proper class of regular cardinals as a linear order `I : Type 1` in
which every set-indexed family (`ι : Type`) is strictly bounded above, each
coordinate forcing as a splitting poset (such as Cohen forcing `Add(κ, 1)`),
Easton conditions as set-sized Easton-supported elements of the product, and
`P × P`-names as well-founded set-branching trees.
-/

namespace OMA.S_mo_385188

/-- A forcing poset with a top (empty) condition that is splitting (atomless):
every condition has two incompatible extensions. -/
structure SplittingPoset where
  Carrier : Type
  le : Carrier → Carrier → Prop
  top : Carrier
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_top : ∀ x, le x top
  splitting : ∀ x, ∃ y z, le y x ∧ le z x ∧ ¬ ∃ w, le w y ∧ le w z

/-- A set-sized Easton-supported condition in the class product forcing over `I`. -/
structure EastonCond {I : Type 1} [LinearOrder I] (Q : I → SplittingPoset) where
  val : ∀ i, (Q i).Carrier
  bounded : ∃ b : I, ∀ i, val i ≠ (Q i).top → i ≤ b
  easton : ∀ μ : I, (∃ α, α < μ) → ∃ α < μ, ∀ i < μ, val i ≠ (Q i).top → i ≤ α

/-- Componentwise forcing extension order on `EastonCond Q`. -/
def EastonCond.le {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (p q : EastonCond Q) : Prop :=
  ∀ i, (Q i).le (p.val i) (q.val i)

/-- Product forcing extension order on `EastonCond Q × EastonCond Q`. -/
def ProdCond.le {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (p q : EastonCond Q × EastonCond Q) : Prop :=
  EastonCond.le p.1 q.1 ∧ EastonCond.le p.2 q.2

/-- A set-sized `P`-name, represented as a well-founded `Type`-branching tree of
subnames paired with forcing conditions. -/
inductive ForcingName (P : Type 1) : Type 1
  | mk (ι : Type) (sub : ι → ForcingName P) (cond : ι → P) : ForcingName P

/-- Canonical action of a map `π : P → P` on `P`-names. -/
def ForcingName.map {P : Type 1} (π : P → P) : ForcingName P → ForcingName P
  | .mk ι sub cond => .mk ι (fun x => ForcingName.map π (sub x)) (fun x => π (cond x))

theorem main :
    ∀ (I : Type 1) [LinearOrder I],
      (∀ (ι : Type) (f : ι → I), ∃ b : I, ∀ x : ι, f x < b) →
      ∀ (Q : I → SplittingPoset)
        (p : EastonCond Q × EastonCond Q)
        (a : ForcingName (EastonCond Q × EastonCond Q)),
        ∃ (π : EastonCond Q × EastonCond Q → EastonCond Q × EastonCond Q) (κ : I),
          (∀ q, π (π q) = q) ∧
          (∀ q r, ProdCond.le q r ↔ ProdCond.le (π q) (π r)) ∧
          π p = p ∧
          ForcingName.map π a = a ∧
          (∀ q, (π q).1.val κ = q.2.val κ ∧ (π q).2.val κ = q.1.val κ) ∧
          (∀ q, ∃ r, ProdCond.le r q ∧
            ¬ ∃ w : EastonCond Q, EastonCond.le w r.1 ∧ EastonCond.le w (π r).1) := by
  sorry

end OMA.S_mo_385188
