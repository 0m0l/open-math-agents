import Mathlib.Init

/-!
# Definable Partition Principle, Partition Principle, and the Axiom of Choice

This file formalizes the core set-theoretic framework for MathOverflow 413658
("Is Definable Partition Principle not equivalent to AC over ZF?").

We define:
- First-order structures for the pure membership language `{∈}` (`SetModel`)
  together with first-order formulas (`Formula`), free-variable tracking
  (`IsFree`, `OnlyVarZeroFree`), and Tarski satisfaction (`Satisfies`).
- Set-theoretic Kuratowski ordered pairs (`IsOrderedPair`), functions
  (`IsFunc`), injections (`IsInjection`), partitions (`IsPartition`), and the
  principles `SatisfiesAC`, `SatisfiesPP`, and `SatisfiesDPP` (the Definable
  Partition Principle for parameter-free formulas with at most one free variable).
- The Zermelo set theory axioms (`IsZermeloModel`: Extensionality, Empty Set,
  Pairing, Union, Power Set, full first-order Separation with parameters, and
  Infinity).
- The main theorem establishes:
  1. For every `SetModel`, `AC → PP → DPP`.
  2. For every extensional `SetModel` and every automorphism `σ`, every
     parameter-free definable set is fixed by `σ`.
  3. There exists a Zermelo set model `M` (the Basic Fraenkel permutation model
     over countably many Quine atoms) in which `DPP` fails (and hence `PP` and
     `AC` also fail), witnessed by explicit parameter-free first-order formulas.
-/

namespace OMA.S_mo_413658

/-- A first-order structure for the pure language of set theory `{∈}`. -/
structure SetModel where
  Carrier : Type
  mem : Carrier → Carrier → Prop

/-- An automorphism of a `SetModel`. -/
structure SetAut (M : SetModel) where
  toFun : M.Carrier → M.Carrier
  invFun : M.Carrier → M.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_mem : ∀ x y, M.mem (toFun x) (toFun y) ↔ M.mem x y

/-- First-order formulas in the pure membership language `{=, ∈}`. -/
inductive Formula : Type
  | eq : Nat → Nat → Formula
  | mem : Nat → Nat → Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | ex : Nat → Formula → Formula

/-- Variable `v` occurs free in formula `φ`. -/
def IsFree (v : Nat) : Formula → Prop
  | .eq i j => v = i ∨ v = j
  | .mem i j => v = i ∨ v = j
  | .neg φ => IsFree v φ
  | .and φ ψ => IsFree v φ ∨ IsFree v ψ
  | .ex k φ => v ≠ k ∧ IsFree v φ

/-- Only variable `0` may occur free in `φ` (parameter-free unary formula). -/
def OnlyVarZeroFree (φ : Formula) : Prop :=
  ∀ v, IsFree v φ → v = 0

/-- Update an assignment `env` at variable index `k` with value `x`. -/
def envUpdate {α : Type} (env : Nat → α) (k : Nat) (x : α) : Nat → α :=
  fun n => if n = k then x else env n

/-- Tarski satisfaction of a first-order `{∈}`-formula in a `SetModel`. -/
def Satisfies (M : SetModel) : (Nat → M.Carrier) → Formula → Prop
  | env, .eq i j => env i = env j
  | env, .mem i j => M.mem (env i) (env j)
  | env, .neg φ => ¬ Satisfies M env φ
  | env, .and φ ψ => Satisfies M env φ ∧ Satisfies M env ψ
  | env, .ex k φ => ∃ x : M.Carrier, Satisfies M (envUpdate env k x) φ

/-- `a` is the set defined by the parameter-free unary formula `φ` in `M`. -/
def DefinesSet (M : SetModel) (φ : Formula) (a : M.Carrier) : Prop :=
  OnlyVarZeroFree φ ∧ ∀ x : M.Carrier, M.mem x a ↔ Satisfies M (fun _ => x) φ

/-- `s` is the singleton `{x}` in `M`. -/
def IsSingleton (M : SetModel) (x s : M.Carrier) : Prop :=
  ∀ z : M.Carrier, M.mem z s ↔ z = x

/-- `p` is the unordered pair `{x, y}` in `M`. -/
def IsUnorderedPair (M : SetModel) (x y p : M.Carrier) : Prop :=
  ∀ z : M.Carrier, M.mem z p ↔ (z = x ∨ z = y)

/-- `p` is the Kuratowski ordered pair `{{x}, {x, y}}` in `M`. -/
def IsOrderedPair (M : SetModel) (x y p : M.Carrier) : Prop :=
  ∃ s u : M.Carrier,
    IsSingleton M x s ∧ IsUnorderedPair M x y u ∧ IsUnorderedPair M s u p

/-- `f` is a function (set of Kuratowski pairs) from `dom` to `cod` in `M`. -/
def IsFunc (M : SetModel) (f dom cod : M.Carrier) : Prop :=
  (∀ p : M.Carrier, M.mem p f →
    ∃ x y : M.Carrier, M.mem x dom ∧ M.mem y cod ∧ IsOrderedPair M x y p) ∧
  (∀ x : M.Carrier, M.mem x dom →
    (∃ y p : M.Carrier, M.mem y cod ∧ M.mem p f ∧ IsOrderedPair M x y p) ∧
    (∀ y₁ y₂ p₁ p₂ : M.Carrier,
      M.mem p₁ f → M.mem p₂ f →
      IsOrderedPair M x y₁ p₁ → IsOrderedPair M x y₂ p₂ → y₁ = y₂))

/-- `f` is an injection from `dom` into `cod` in `M`. -/
def IsInjection (M : SetModel) (f dom cod : M.Carrier) : Prop :=
  IsFunc M f dom cod ∧
  ∀ x₁ x₂ y p₁ p₂ : M.Carrier,
    M.mem x₁ dom → M.mem x₂ dom →
    M.mem p₁ f → M.mem p₂ f →
    IsOrderedPair M x₁ y p₁ → IsOrderedPair M x₂ y p₂ → x₁ = x₂

/-- `B` is a partition of `A` in `M`: nonempty pairwise-disjoint subsets of `A`
whose union is `A`. -/
def IsPartition (M : SetModel) (B A : M.Carrier) : Prop :=
  (∀ b : M.Carrier, M.mem b B →
    (∃ x : M.Carrier, M.mem x b) ∧ ∀ x : M.Carrier, M.mem x b → M.mem x A) ∧
  (∀ b₁ b₂ x : M.Carrier,
    M.mem b₁ B → M.mem b₂ B → M.mem x b₁ → M.mem x b₂ → b₁ = b₂) ∧
  (∀ x : M.Carrier, M.mem x A → ∃ b : M.Carrier, M.mem b B ∧ M.mem x b)

/-- The Axiom of Choice in `M`: every family `B` of nonempty subsets of `U`
admits a choice function `f : B → U` with `f(b) ∈ b`. -/
def SatisfiesAC (M : SetModel) : Prop :=
  ∀ B U : M.Carrier,
    (∀ b : M.Carrier, M.mem b B →
      (∃ x : M.Carrier, M.mem x b) ∧ ∀ x : M.Carrier, M.mem x b → M.mem x U) →
    ∃ f : M.Carrier,
      IsFunc M f B U ∧
      ∀ b y p : M.Carrier,
        M.mem b B → M.mem p f → IsOrderedPair M b y p → M.mem y b

/-- The Partition Principle in `M`: every partition `B` of `A` injects into `A`. -/
def SatisfiesPP (M : SetModel) : Prop :=
  ∀ B A : M.Carrier, IsPartition M B A → ∃ f : M.Carrier, IsInjection M f B A

/-- The Definable Partition Principle in `M`: for any parameter-free unary
formulas `φ, ψ` defining `A, B` with `B` a partition of `A`, there is an
injection `f : B → A` in `M`. -/
def SatisfiesDPP (M : SetModel) : Prop :=
  ∀ (φ ψ : Formula) (A B : M.Carrier),
    DefinesSet M φ A → DefinesSet M ψ B → IsPartition M B A →
    ∃ f : M.Carrier, IsInjection M f B A

/-- Axiom of Extensionality. -/
def SatisfiesExtensionality (M : SetModel) : Prop :=
  ∀ x y : M.Carrier, (∀ z : M.Carrier, M.mem z x ↔ M.mem z y) → x = y

/-- Axiom of Empty Set. -/
def SatisfiesEmpty (M : SetModel) : Prop :=
  ∃ e : M.Carrier, ∀ z : M.Carrier, ¬ M.mem z e

/-- Axiom of Pairing. -/
def SatisfiesPairing (M : SetModel) : Prop :=
  ∀ x y : M.Carrier, ∃ p : M.Carrier, IsUnorderedPair M x y p

/-- Axiom of Union. -/
def SatisfiesUnion (M : SetModel) : Prop :=
  ∀ a : M.Carrier, ∃ u : M.Carrier,
    ∀ z : M.Carrier, M.mem z u ↔ ∃ y : M.Carrier, M.mem y a ∧ M.mem z y

/-- Axiom of Power Set. -/
def SatisfiesPowerSet (M : SetModel) : Prop :=
  ∀ a : M.Carrier, ∃ p : M.Carrier,
    ∀ y : M.Carrier, M.mem y p ↔ ∀ z : M.Carrier, M.mem z y → M.mem z a

/-- Full first-order Axiom Schema of Separation with parameters. -/
def SatisfiesSeparation (M : SetModel) : Prop :=
  ∀ (φ : Formula) (env : Nat → M.Carrier) (a : M.Carrier),
    ∃ b : M.Carrier,
      ∀ z : M.Carrier, M.mem z b ↔ (M.mem z a ∧ Satisfies M (envUpdate env 0 z) φ)

/-- Axiom of Infinity (existence of an inductive set closed under von Neumann successor). -/
def SatisfiesInfinity (M : SetModel) : Prop :=
  ∃ w : M.Carrier,
    (∃ e : M.Carrier, M.mem e w ∧ ∀ z : M.Carrier, ¬ M.mem z e) ∧
    (∀ x : M.Carrier, M.mem x w →
      ∃ s : M.Carrier, M.mem s w ∧
        ∀ z : M.Carrier, M.mem z s ↔ (M.mem z x ∨ z = x))

/-- A model of Zermelo set theory (Extensionality, Empty, Pairing, Union,
Power Set, full Separation, and Infinity). -/
def IsZermeloModel (M : SetModel) : Prop :=
  SatisfiesExtensionality M ∧
  SatisfiesEmpty M ∧
  SatisfiesPairing M ∧
  SatisfiesUnion M ∧
  SatisfiesPowerSet M ∧
  SatisfiesSeparation M ∧
  SatisfiesInfinity M

/-- Main theorem for `mo-413658`:
1. Over any `SetModel`, `AC → PP → DPP`.
2. Over any extensional `SetModel`, every automorphism fixes every
   parameter-free definable set.
3. There exists a Zermelo set model `M` in which `DPP` fails (hence `PP` and
   `AC` also fail), witnessed by explicit parameter-free unary formulas `φ, ψ`
   defining a set `A` and a partition `B` of `A` admitting no injection `B → A`
   in `M`. -/
theorem main :
    (∀ M : SetModel, SatisfiesAC M → SatisfiesPP M) ∧
    (∀ M : SetModel, SatisfiesPP M → SatisfiesDPP M) ∧
    (∀ (M : SetModel) (hExt : SatisfiesExtensionality M)
       (σ : SetAut M) (φ : Formula) (a : M.Carrier),
       DefinesSet M φ a → σ.toFun a = a) ∧
    (∃ M : SetModel,
      IsZermeloModel M ∧
      ¬ SatisfiesDPP M ∧
      ¬ SatisfiesPP M ∧
      ¬ SatisfiesAC M) := by
  sorry

end OMA.S_mo_413658
