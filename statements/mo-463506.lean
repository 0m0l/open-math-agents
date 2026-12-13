import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_463506

/-!
# Variants of Replacement under DeExtensionality (MO #463506)

Formalization of MathOverflow #463506 (*Which of the known variants of Replacement can survive
DeExtensionality?*):
- Over a general membership structure `(U, mem)`, define co-extensionality `x ≡ y`, subset
  `x ⊆ y`, `Extensionality`, `DeExtensionality` (`∀ A, ¬ ∃ B, ∀ A', A' ≡ A → A' ∈ B`),
  usual `Powerset`, `Powerset*` (`∀ A, ∃ P, ∀ y ⊆ A, ∃ y' ∈ P, y' ≡ y`), `Empty`, `Pairing`,
  `Union`, `Separation`, functional `Replacement`, `Collection`, `Boundedness`,
  co-extensional `ExtReplacement`, and full-image co-extensional `FullExtReplacement`.
- **Part 1 (Relative Consistency / Model-Theoretic Survival)**: For any base set-theoretic
  model `M` with an injective pairing operation satisfying `Empty`, `Pairing`, `Union`,
  `Separation`, `Powerset`, `Replacement`, and `Collection`, there exists a membership
  structure `S` (the tagged model `M × M`) satisfying `DeExtensionality`, `¬ Extensionality`,
  `Powerset*`, `¬ Powerset`, `Empty`, `Pairing`, `Union`, `Separation`, and all surviving
  variants of Replacement (`Replacement`, `Collection`, `Boundedness`, and `ExtReplacement`).
- **Part 2 (Universal Survival & Impossibility Laws)**: Over any membership structure `S`:
  1. If `S` is inhabited, `DeExtensionality S → ¬ UsualPowerset S`.
  2. If `S` is inhabited and satisfies `Pairing S`, `DeExtensionality S → ¬ FullExtReplacement S`.
  3. `Collection S → Union S → Boundedness S`.
  4. `Collection S → ExtReplacement S`.
- **Part 3 (Concrete Positive & Negative Witnesses)**:
  - A concrete nonempty-membership structure (hereditarily finite tagged sets) satisfying
    `DeExtensionality`, `¬ Extensionality`, `¬ UsualPowerset`, `¬ FullExtReplacement`,
    `Empty`, `Pairing`, and `Union`.
  - A concrete nonempty-membership structure (`Bool`) satisfying `Extensionality` and
    `¬ DeExtensionality`.
-/

/-- A general first-order membership structure `(U, ∈)`. -/
structure MemStruct where
  U : Type
  mem : U → U → Prop

/-- Co-extensionality `x ≡ y`: having the exact same elements. -/
def Coext (S : MemStruct) (x y : S.U) : Prop :=
  ∀ z : S.U, S.mem z x ↔ S.mem z y

/-- Subset relation `x ⊆ y`. -/
def Sub (S : MemStruct) (x y : S.U) : Prop :=
  ∀ z : S.U, S.mem z x → S.mem z y

/-- Axiom of Extensionality. -/
def Extensionality (S : MemStruct) : Prop :=
  ∀ x y : S.U, Coext S x y → x = y

/-- Axiom of DeExtensionality: no set contains all co-extensional copies of any set `A`. -/
def DeExtensionality (S : MemStruct) : Prop :=
  ∀ A : S.U, ¬ ∃ B : S.U, ∀ A' : S.U, Coext S A' A → S.mem A' B

/-- Existence of an empty set. -/
def HasEmpty (S : MemStruct) : Prop :=
  ∃ e : S.U, ∀ z : S.U, ¬ S.mem z e

/-- Axiom of Pairing. -/
def Pairing (S : MemStruct) : Prop :=
  ∀ a b : S.U, ∃ p : S.U, ∀ z : S.U, S.mem z p ↔ z = a ∨ z = b

/-- Axiom of Union. -/
def UnionAx (S : MemStruct) : Prop :=
  ∀ A : S.U, ∃ u : S.U, ∀ z : S.U, S.mem z u ↔ ∃ x : S.U, S.mem x A ∧ S.mem z x

/-- Schema of Separation (over arbitrary predicates). -/
def Separation (S : MemStruct) : Prop :=
  ∀ (A : S.U) (P : S.U → Prop), ∃ B : S.U, ∀ z : S.U, S.mem z B ↔ S.mem z A ∧ P z

/-- Usual Axiom of Powerset. -/
def UsualPowerset (S : MemStruct) : Prop :=
  ∀ A : S.U, ∃ P : S.U, ∀ y : S.U, Sub S y A → S.mem y P

/-- Weakened Axiom of Powerset (`Powerset*`): every subset has a co-extensional copy in `P`. -/
def PowersetStar (S : MemStruct) : Prop :=
  ∀ A : S.U, ∃ P : S.U, ∀ y : S.U, Sub S y A → ∃ y' : S.U, S.mem y' P ∧ Coext S y' y

/-- Functional Replacement schema. -/
def Replacement (S : MemStruct) : Prop :=
  ∀ (A : S.U) (R : S.U → S.U → Prop),
    (∀ x y₁ y₂ : S.U, R x y₁ → R x y₂ → y₁ = y₂) →
    ∃ B : S.U, ∀ y : S.U, S.mem y B ↔ ∃ x : S.U, S.mem x A ∧ R x y

/-- Collection schema: every total relation on `A` has witnesses collected in a set `B`. -/
def Collection (S : MemStruct) : Prop :=
  ∀ (A : S.U) (R : S.U → S.U → Prop),
    (∀ x : S.U, S.mem x A → ∃ y : S.U, R x y) →
    ∃ B : S.U, ∀ x : S.U, S.mem x A → ∃ y : S.U, S.mem y B ∧ R x y

/-- Boundedness schema: if each `x ∈ A` has a set bounding `{y | R x y}`, a single set bounds all. -/
def Boundedness (S : MemStruct) : Prop :=
  ∀ (A : S.U) (R : S.U → S.U → Prop),
    (∀ x : S.U, S.mem x A → ∃ b : S.U, ∀ y : S.U, R x y → S.mem y b) →
    ∃ B : S.U, ∀ x : S.U, S.mem x A → ∀ y : S.U, R x y → S.mem y B

/-- Co-extensional Replacement: Collection restricted to relations functional up to `≡`. -/
def ExtReplacement (S : MemStruct) : Prop :=
  ∀ (A : S.U) (R : S.U → S.U → Prop),
    (∀ x y₁ y₂ : S.U, R x y₁ → R x y₂ → Coext S y₁ y₂) →
    (∀ x : S.U, S.mem x A → ∃ y : S.U, R x y) →
    ∃ B : S.U, ∀ x : S.U, S.mem x A → ∃ y : S.U, S.mem y B ∧ R x y

/-- Full-image co-extensional Replacement: collects *all* outputs of a `≡`-functional relation. -/
def FullExtReplacement (S : MemStruct) : Prop :=
  ∀ (A : S.U) (R : S.U → S.U → Prop),
    (∀ x y₁ y₂ : S.U, R x y₁ → R x y₂ → Coext S y₁ y₂) →
    ∃ B : S.U, ∀ x : S.U, S.mem x A → ∀ y : S.U, R x y → S.mem y B

/-- A base set-theoretic model supporting an injective pairing operation (such as any ZF model). -/
structure ZFBaseModel extends MemStruct where
  pair : U → U → U
  pair_inj : ∀ {a₁ b₁ a₂ b₂ : U}, pair a₁ b₁ = pair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂
  hasEmpty : HasEmpty toMemStruct
  pairing : Pairing toMemStruct
  unionAx : UnionAx toMemStruct
  separation : Separation toMemStruct
  powerset : UsualPowerset toMemStruct
  replacement : Replacement toMemStruct
  collection : Collection toMemStruct

/-- Main theorem of MO #463506:
1. Relative consistency: any `ZFBaseModel` yields a model of `DeExtensionality + Powerset* +
   Empty + Pairing + Union + Separation` in which `Replacement`, `Collection`, `Boundedness`,
   and `ExtReplacement` all survive (while `Extensionality` and `UsualPowerset` fail).
2. Universal impossibility and implication laws under `DeExtensionality`.
3. Non-degenerate concrete positive and negative witnesses. -/
theorem main :
    -- (1) Relative consistency: surviving variants of Replacement under DeExtensionality + Powerset*
    (∀ M : ZFBaseModel,
      ∃ S : MemStruct,
        DeExtensionality S ∧
        ¬ Extensionality S ∧
        PowersetStar S ∧
        ¬ UsualPowerset S ∧
        HasEmpty S ∧
        Pairing S ∧
        UnionAx S ∧
        Separation S ∧
        Replacement S ∧
        Collection S ∧
        Boundedness S ∧
        ExtReplacement S) ∧
    -- (2a) Usual Powerset never survives DeExtensionality in any inhabited structure
    (∀ S : MemStruct, Nonempty S.U → DeExtensionality S → ¬ UsualPowerset S) ∧
    -- (2b) Full-image co-extensional Replacement never survives DeExtensionality + Pairing
    (∀ S : MemStruct, Nonempty S.U → Pairing S → DeExtensionality S → ¬ FullExtReplacement S) ∧
    -- (2c) Collection + Union universally implies Boundedness and ExtReplacement
    (∀ S : MemStruct, Collection S → UnionAx S → Boundedness S ∧ ExtReplacement S) ∧
    -- (3a) Concrete nonempty-membership positive witness of DeExtensionality
    (∃ S : MemStruct,
      (∃ x y : S.U, S.mem x y) ∧
      DeExtensionality S ∧
      ¬ Extensionality S ∧
      ¬ UsualPowerset S ∧
      ¬ FullExtReplacement S ∧
      HasEmpty S ∧
      Pairing S ∧
      UnionAx S) ∧
    -- (3b) Concrete nonempty-membership negative witness (Extensionality ∧ ¬ DeExtensionality)
    (∃ S : MemStruct,
      (∃ x y : S.U, S.mem x y) ∧
      Extensionality S ∧
      ¬ DeExtensionality S) := by
  sorry

end OMA.S_mo_463506
