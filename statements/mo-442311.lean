import Mathlib.Logic.Basic

/-!
# Weak Trichotomy Principles in the Absence of Choice (mo-442311)

Formalizes cardinal trichotomy, generalized κ-trichotomy (Tarski 1964; Feldman–Orhon),
dual surjection-order κ-trichotomy (Rodbanjong–Vejjajiva; Karagila), and weak choice
principles implying infinite κ-trichotomy in choiceless classical set theory.

To prevent any hidden appeal to Lean's built-in `Classical.choice`, all maps are
represented as ZF functional relations (`IsFunRel`) and classical logic is supplied
explicitly via `hLEM : ∀ P : Prop, P ∨ ¬ P`.
-/

namespace OMA.S_mo_442311

universe u v

/-- A binary relation is functional (a ZF function graph). -/
def IsFunRel {α : Type u} {β : Type v} (R : α → β → Prop) : Prop :=
  ∀ a : α, ∃ b : β, R a b ∧ ∀ b' : β, R a b' → b' = b

/-- An injective functional relation (a ZF injection). -/
def IsInjRel {α : Type u} {β : Type v} (R : α → β → Prop) : Prop :=
  IsFunRel R ∧ ∀ a₁ a₂ b, R a₁ b → R a₂ b → a₁ = a₂

/-- A surjective functional relation (a ZF surjection). -/
def IsSurjRel {α : Type u} {β : Type v} (R : α → β → Prop) : Prop :=
  IsFunRel R ∧ ∀ b : β, ∃ a : α, R a b

/-- A bijective functional relation (a ZF bijection). -/
def IsBijRel {α : Type u} {β : Type v} (R : α → β → Prop) : Prop :=
  IsInjRel R ∧ ∀ b : β, ∃ a : α, R a b

/-- Injection cardinal ordering |A| ≤ |B|. -/
def CardLe (A : Type u) (B : Type v) : Prop :=
  ∃ R : A → B → Prop, IsInjRel R

/-- Cardinal equinumerosity |A| = |B|. -/
def CardEq (A : Type u) (B : Type v) : Prop :=
  ∃ R : A → B → Prop, IsBijRel R

/-- Cardinal comparability in the injection order. -/
def CardComp (A : Type u) (B : Type u) : Prop :=
  CardLe A B ∨ CardLe B A

/-- Dual (surjection) cardinal ordering |A| ≤* |B|: A is empty or B surjects onto A. -/
def DualCardLe (A : Type u) (B : Type v) : Prop :=
  (A → False) ∨ ∃ R : B → A → Prop, IsSurjRel R

/-- Cardinal comparability in the dual surjection order. -/
def DualCardComp (A : Type u) (B : Type u) : Prop :=
  DualCardLe A B ∨ DualCardLe B A

/-- A strict well-ordering on a type. -/
structure IsWellOrder (α : Type u) (r : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬ r a a
  trans : ∀ a b c, r a b → r b c → r a c
  trichot : ∀ a b, r a b ∨ a = b ∨ r b a
  wf : WellFounded r

/-- The Well-Ordering Principle at universe level u. -/
def WOP : Prop :=
  ∀ α : Type u, ∃ r : α → α → Prop, IsWellOrder α r

/-- Generalized κ-trichotomy: every κ-indexed family contains a comparable pair. -/
def GenTrichotomy (κ : Type u) : Prop :=
  ∀ F : κ → Type u, ∃ i j : κ, i ≠ j ∧ CardComp (F i) (F j)

/-- Dual generalized κ-trichotomy in the surjection order. -/
def DualGenTrichotomy (κ : Type u) : Prop :=
  ∀ F : κ → Type u, ∃ i j : κ, i ≠ j ∧ DualCardComp (F i) (F j)

/-- Finite n-trichotomy (Tarski 1964; Feldman–Orhon). -/
def FinTrichotomy (n : Nat) : Prop :=
  ∀ F : Fin n → Type u, ∃ i j : Fin n, i ≠ j ∧ CardComp (F i) (F j)

/-- Dual finite n-trichotomy (Rodbanjong–Vejjajiva; Karagila). -/
def DualFinTrichotomy (n : Nat) : Prop :=
  ∀ F : Fin n → Type u, ∃ i j : Fin n, i ≠ j ∧ DualCardComp (F i) (F j)

/-- Bounded-base weak choice principle: relative to a well-ordered index family of
    bases B : ι → Type u, every set is equinumerous to B c × W for some c : ι and
    some well-orderable set W. -/
def BoundedBaseChoice (ι : Type u) (B : ι → Type u) : Prop :=
  (∃ r : ι → ι → Prop, IsWellOrder ι r) ∧
  ∀ X : Type u, ∃ c : ι, ∃ W : Type u,
    (∃ rW : W → W → Prop, IsWellOrder W rW) ∧ CardEq X (B c × W)

/-- Main theorem (choiceless classical set theory, parameterized by LEM):
    1. Classical trichotomy and dual trichotomy are each equivalent to WOP.
    2. Tarski / Feldman–Orhon: for every finite n ≥ 2, FinTrichotomy n ↔ WOP.
    3. Rodbanjong–Vejjajiva / Karagila: for every finite n ≥ 2, DualFinTrichotomy n ↔ WOP.
    4. Monotonicity of generalized κ-trichotomy and dual κ-trichotomy under injections.
    5. Converse direction: the weak choice principle BoundedBaseChoice ι B implies both
       GenTrichotomy κ and DualGenTrichotomy κ for every index type κ not injecting into ι
       (and in particular for κ = (ι → Prop)). -/
theorem main :
    (∀ P : Prop, P ∨ ¬ P) →
    ((WOP.{u} ↔ ∀ A B : Type u, CardComp A B) ∧
     (WOP.{u} ↔ ∀ A B : Type u, DualCardComp A B) ∧
     (∀ n : Nat, 2 ≤ n → (FinTrichotomy.{u} n ↔ WOP.{u})) ∧
     (∀ n : Nat, 2 ≤ n → (DualFinTrichotomy.{u} n ↔ WOP.{u})) ∧
     (∀ κ₁ κ₂ : Type u, CardLe κ₁ κ₂ →
       (GenTrichotomy κ₁ → GenTrichotomy κ₂) ∧
       (DualGenTrichotomy κ₁ → DualGenTrichotomy κ₂)) ∧
     (∀ (ι : Type u) (B : ι → Type u), BoundedBaseChoice ι B →
       (∀ κ : Type u, ¬ CardLe κ ι → GenTrichotomy κ ∧ DualGenTrichotomy κ) ∧
       (GenTrichotomy (ι → Prop) ∧ DualGenTrichotomy (ι → Prop)))) := by
  sorry

end OMA.S_mo_442311
