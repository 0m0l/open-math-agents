import Mathlib.Logic.Equiv.Defs

/-!
MathOverflow 471617: "Which is richer Set or Graph Theory?"
https://mathoverflow.net/questions/471617

We formalize the mono-sorted first-order `Structure Theory` presented in the post
(primitives `=`, `mem` (`ε`), `edge` (`: ⇁`), and partial unary `S` (`𝔖`))
together with all axioms I–V (Extensionality, Elements, Flatness, Comprehension,
Directionality, Simplicity, Dichotomy, Edges, Domain, Abstraction, Structures,
Freedum, and Nodes), and prove that no model of this theory exists (inconsistency),
answering "Can ZFC interpret this theory?" in the negative.
-/

namespace OMA.S_mo_471617

section Language

variable {U : Type}

def isElm (mem : U → U → Prop) (y : U) : Prop :=
  ∃ x : U, mem y x

def isAtom (mem : U → U → Prop) (a : U) : Prop :=
  ∀ z : U, mem z a ↔ (isElm mem z ∧ z = a)

def isNode (edge : U → U → U → Prop) (a : U) : Prop :=
  ∃ b x : U, edge x a b ∨ edge x b a

def isEdge (edge : U → U → U → Prop) (x : U) : Prop :=
  ∃ a b : U, edge x a b

def isGraph (mem : U → U → Prop) (edge : U → U → U → Prop) (G : U) : Prop :=
  ∀ x a b : U, mem x G → edge x a b → mem a G ∧ mem b G

def isSimple (mem : U → U → Prop) (edge : U → U → U → Prop) (G : U) : Prop :=
  isGraph mem edge G ∧
    ∀ u v e₁ e₂ : U, mem e₁ G → mem e₂ G →
      (edge e₁ u v ∨ edge e₁ v u) → (edge e₂ u v ∨ edge e₂ v u) → e₁ = e₂

def isConnected (mem : U → U → Prop) (edge : U → U → U → Prop) (X Y : U) : Prop :=
  ∃ x a b : U, edge x a b ∧ ((mem a X ∧ mem b Y) ∨ (mem a Y ∧ mem b X))

def isSeparate (mem : U → U → Prop) (edge : U → U → U → Prop) (X Y : U) : Prop :=
  isGraph mem edge X ∧ isGraph mem edge Y ∧ ¬ isConnected mem edge X Y

def isUnion (mem : U → U → Prop) (G X Y : U) : Prop :=
  ∀ z : U, mem z G ↔ (mem z X ∨ mem z Y)

def isContinuous (mem : U → U → Prop) (edge : U → U → U → Prop) (G : U) : Prop :=
  isGraph mem edge G ∧ ¬ ∃ X Y : U, X ≠ Y ∧ isSeparate mem edge X Y ∧ isUnion mem G X Y

def isSCG (mem : U → U → Prop) (edge : U → U → U → Prop) (G : U) : Prop :=
  isSimple mem edge G ∧ isContinuous mem edge G

def isGraphIso (mem : U → U → Prop) (edge : U → U → U → Prop) (G F : U) : Prop :=
  isGraph mem edge G ∧ isGraph mem edge F ∧
    ∃ f : {a : U // mem a G ∧ isNode edge a} ≃ {b : U // mem b F ∧ isNode edge b},
      ∀ a b : {a : U // mem a G ∧ isNode edge a},
        (∃ x : U, mem x G ∧ edge x a.1 b.1) ↔
        (∃ y : U, mem y F ∧ edge y (f a).1 (f b).1)

end Language

structure StructureTheory (U : Type) where
  nonempty : Nonempty U
  mem : U → U → Prop
  edge : U → U → U → Prop
  S : U → Option U
  -- II. Axioms about rudimentary membership
  extensionality : ∀ x y : U, (∀ z : U, mem z x ↔ mem z y) → x = y
  elements : ∀ x : U, ∃ y : U, mem y x
  flatness : ∀ x y z : U, mem x y → y ≠ x → ¬ mem y z
  comprehension : ∀ φ : U → Prop, (∃ y : U, isElm mem y ∧ φ y) →
    ∃ x : U, ∀ y : U, mem y x ↔ (isElm mem y ∧ φ y)
  -- III. Axioms about Edges
  directionality : ∀ x a b y c d : U, edge x a b → edge y c d → (x = y ↔ (a = c ∧ b = d))
  simplicity : ∀ x a b : U, edge x a b → isAtom mem x ∧ isAtom mem a ∧ isAtom mem b
  dichotomy : ∀ a : U, isNode edge a → ¬ isEdge edge a
  edges_total : ∀ a b : U, isNode edge a → isNode edge b →
    ∃ x y : U, edge x a b ∧ edge y b a
  -- IV. Axioms about structures
  domain : ∀ X : U, (∃ a : U, S X = some a) ↔ isGraph mem edge X
  abstraction : ∀ G F : U, isGraph mem edge G → isGraph mem edge F →
    ((∃ s : U, S G = some s ∧ S F = some s) ↔ isGraphIso mem edge G F)
  structures_atom : ∀ G s : U, isGraph mem edge G → S G = some s → isAtom mem s
  freedum : ∀ G s : U, isGraph mem edge G → S G = some s →
    ¬ isNode edge s ∧ ¬ isEdge edge s
  -- V. Axioms about Graphs
  nodes_exhaust : ∀ G : U, isSCG mem edge G → ∃ a : U, isNode edge a ∧ ¬ mem a G

/-- The `Structure Theory` of MO 471617 is inconsistent (has no model, hence cannot be interpreted in ZFC). -/
theorem main : ∀ (U : Type), StructureTheory U → False := by
  sorry

end OMA.S_mo_471617
