import Mathlib.Logic.Equiv.Defs

/-!
MathOverflow 397581: "Can this graph theory serve as a foundational theory of mathematics?"
https://mathoverflow.net/questions/397581

We formalize the mono-sorted first-order structure theory presented in the post
(primitives `=`, `mem` (`∈`), partial ternary `arrow` (`→`), total unary `S`)
together with all of its definitions and axioms (Sets, Direction, Incompatibility,
Size, Structure, and Choice), and state that the theory is inconsistent (has no model),
so it cannot serve as a foundational theory of mathematics.
-/

namespace OMA.S_mo_397581

section Language

variable {U : Type}

def isSingleton (mem : U → U → Prop) (x : U) : Prop :=
  ∀ z : U, mem z x ↔ z = x

def isNode (arrow : U → U → U → Prop) (a : U) : Prop :=
  ∃ x b : U, arrow x a b ∨ arrow x b a

def isArrow (arrow : U → U → U → Prop) (x : U) : Prop :=
  ∃ a b : U, arrow x a b

def isGraph (mem : U → U → Prop) (arrow : U → U → U → Prop) (G : U) : Prop :=
  ∀ x a b : U, mem x G → arrow x a b → mem a G ∧ mem b G

def isScatter (mem : U → U → Prop) (arrow : U → U → U → Prop) (s : U) : Prop :=
  ∀ x : U, mem x s → isNode arrow x

def isScatterOf (mem : U → U → Prop) (arrow : U → U → U → Prop) (s G : U) : Prop :=
  isScatter mem arrow s ∧ ∀ x : U, mem x s ↔ (mem x G ∧ isNode arrow x)

def isSubgraph (mem : U → U → Prop) (arrow : U → U → U → Prop) (H G : U) : Prop :=
  isGraph mem arrow H ∧ isGraph mem arrow G ∧ ∀ x : U, mem x H → mem x G

def isUnion (mem : U → U → Prop) (G X Y : U) : Prop :=
  ∀ z : U, mem z G ↔ (mem z X ∨ mem z Y)

def isSeparate (mem : U → U → Prop) (arrow : U → U → U → Prop) (X Y : U) : Prop :=
  isGraph mem arrow X ∧ isGraph mem arrow Y ∧
    ¬ ∃ k a b : U, arrow k a b ∧ ((mem a X ∧ mem b Y) ∨ (mem a Y ∧ mem b X))

def isContinuous (mem : U → U → Prop) (arrow : U → U → U → Prop) (G : U) : Prop :=
  isGraph mem arrow G ∧
    ¬ ∃ X Y : U, X ≠ Y ∧ isSeparate mem arrow X Y ∧ isUnion mem G X Y

def isMoiety (mem : U → U → Prop) (arrow : U → U → U → Prop) (M G : U) : Prop :=
  isSubgraph mem arrow M G ∧ isContinuous mem arrow M ∧
    ∀ H : U, isSubgraph mem arrow H G → isContinuous mem arrow H →
      (∀ z : U, mem z M → mem z H) → H = M

def Subnumerous (mem : U → U → Prop) (A B : U) : Prop :=
  ∃ f : {x : U // mem x A} → {y : U // mem y B}, Function.Injective f

def StrictlySubnumerous (mem : U → U → Prop) (A B : U) : Prop :=
  Subnumerous mem A B ∧ ¬ Subnumerous mem B A

def isGraphIso (mem : U → U → Prop) (arrow : U → U → U → Prop) (X Y : U) : Prop :=
  ∃ sx sy : U, isScatterOf mem arrow sx X ∧ isScatterOf mem arrow sy Y ∧
    ∃ f : {a : U // mem a sx} ≃ {b : U // mem b sy},
      ∀ (a : {a : U // mem a sx}) (b : {b : U // mem b sx}),
        (∃ k : U, mem k X ∧ arrow k a.1 b.1) ↔
        (∃ l : U, mem l Y ∧ arrow l (f a).1 (f b).1)

end Language

structure StructureTheory (U : Type) where
  mem : U → U → Prop
  arrow : U → U → U → Prop
  S : U → U
  -- Axioms for sets
  extensionality : ∀ x y : U, (∀ z : U, mem z x ↔ mem z y) → x = y
  membership : ∀ x y : U, mem x y → ∀ z : U, mem z x → z = x
  atomicity : ∀ x : U, ∃ y : U, mem y x
  comprehension : ∀ φ : U → Prop, (∃ y : U, isSingleton mem y ∧ φ y) →
    ∃ x : U, ∀ y : U, mem y x ↔ (isSingleton mem y ∧ φ y)
  -- Axioms about direction
  naturality : ∀ x a b : U, arrow x a b →
    isSingleton mem x ∧ isSingleton mem a ∧ isSingleton mem b
  uniqueness : ∀ x a b y c d : U, arrow x a b → arrow y c d →
    (x = y ↔ (a = c ∧ b = d))
  -- Incompatibility axioms
  dichotomy : ∀ a : U, isNode arrow a → ¬ isArrow arrow a
  duality : ∀ a : U, isSingleton mem a → isNode arrow a ∨ isArrow arrow a
  -- Set of all nodes and size predicates
  nodesSet : U
  nodesSet_spec : ∀ x : U, mem x nodesSet ↔ isNode arrow x
  -- Size axioms
  infinity : ∃ G : U, isGraph mem arrow G ∧
    (∃ s : U, isScatterOf mem arrow s G ∧ StrictlySubnumerous mem s nodesSet ∧
      ∃ f : Nat → {x : U // mem x s}, Function.Injective f)
  power : ∀ G : U, isGraph mem arrow G →
    (∃ s : U, isScatterOf mem arrow s G ∧ StrictlySubnumerous mem s nodesSet) →
    ∃ P : U, isGraph mem arrow P ∧
      (∃ sp : U, isScatterOf mem arrow sp P ∧ StrictlySubnumerous mem sp nodesSet) ∧
      (∀ M : U, isMoiety mem arrow M P →
        ∃ H : U, isSubgraph mem arrow H G ∧ isGraphIso mem arrow M H) ∧
      (∀ M₁ M₂ : U, isMoiety mem arrow M₁ P → isMoiety mem arrow M₂ P →
        isGraphIso mem arrow M₁ M₂ → M₁ = M₂) ∧
      (∀ H : U, isSubgraph mem arrow H G →
        ∃ M : U, isMoiety mem arrow M P ∧ isGraphIso mem arrow H M)
  inaccessibility : ∀ G : U, isGraph mem arrow G →
    (∃ k : U, isScatter mem arrow k ∧ StrictlySubnumerous mem k nodesSet ∧
      ∃ f : {M : U // isMoiety mem arrow M G} → {y : U // mem y k}, Function.Injective f) →
    (∀ M : U, isMoiety mem arrow M G →
      ∃ sm : U, isScatterOf mem arrow sm M ∧ StrictlySubnumerous mem sm nodesSet) →
    ∃ sg : U, isScatterOf mem arrow sg G ∧ StrictlySubnumerous mem sg nodesSet
  -- Axioms about structure
  abstraction : ∀ x y : U, isGraph mem arrow x → isGraph mem arrow y →
    isGraphIso mem arrow x y → S x = S y
  canonicity : ∀ x : U, isGraph mem arrow x → isGraphIso mem arrow (S x) x
  separateness : ∀ G H : U, G ≠ H →
    isContinuous mem arrow G →
    (∃ sg : U, isScatterOf mem arrow sg G ∧ StrictlySubnumerous mem sg nodesSet) →
    isContinuous mem arrow H →
    (∃ sh : U, isScatterOf mem arrow sh H ∧ StrictlySubnumerous mem sh nodesSet) →
    ∀ z : U, ¬ (mem z (S G) ∧ mem z (S H))
  -- Choice
  choice : ∀ G : U, isGraph mem arrow G →
    ∃ C : U, isGraph mem arrow C ∧ isScatter mem arrow C ∧
      ∀ M : U, isMoiety mem arrow M G → ∃! a : U, mem a C ∧ mem a M

/-- The structure theory of MO 397581 is inconsistent: no model exists. -/
theorem main : ∀ (U : Type), StructureTheory U → False := by
  sorry

end OMA.S_mo_397581
