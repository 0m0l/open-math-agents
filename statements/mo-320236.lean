import Mathlib.Init

namespace OMA.S_mo_320236

/-!
# Proper Classes in Bounded Zermelo Set Theory (`mo-320236`)

First-principles formalization of definable classes and proper classes across
ZFC (Full Separation + Replacement), Zermelo Set Theory (`Z`: Full Separation),
and Bounded Zermelo Set Theory (`BZ`: `Δ₀`-Separation):

1. **First-order language of set theory `SetForm`** with explicit `IsDelta0`
   (bounded-quantifier) and `IsSigma1` syntactic fragments, Tarski satisfaction
   `Sat`, definable classes, bounded classes (subclasses of a set), sets, and
   proper classes.
2. **General separation and replacement laws**:
   - Under Full Separation (`Z`), every definable subclass of a set is a set,
     so a definable class is a proper class iff it is not contained in any set.
   - Under `Δ₀`-Separation (`BZ`), every `Δ₀`-definable subclass of a set is a set.
   - Under Replacement (`ZFC`), every definable functional image of a set is a set.
3. **Concrete model `ZModel` of Zermelo Set Theory (`V_{ω+ω}`)**:
   Satisfies Extensionality, Empty Set, Pairing, Union, Power Set, Infinity,
   and Full Separation, yet contains the definable countable class
   `IterPowOmega` of all finitely iterated power sets `{Pⁿ(ω) : n ∈ ℕ}`, which
   is a proper class (not contained in any set), witnessing
   `¬ SatisfiesReplacement ZModel`.
4. **Concrete model `BZModel` of Bounded Zermelo Set Theory**:
   A transitive submodel of `ZModel` satisfying Extensionality, Empty Set,
   Pairing, Union, Infinity, and `Δ₀`-Separation, yet possessing an explicit
   `Σ₁`-definable class `evenClass` that is a subclass of the set `ω`
   (`IsBoundedClass`) while failing to be a set (`IsProperClass`), witnessing
   `¬ SatisfiesFullSep BZModel` and demonstrating that in Bounded Zermelo set
   theory a definable subclass of a set can be a proper class solely due to
   quantifier complexity.
-/

/-- Formulas of first-order set theory with de Bruijn indices and explicit bounded quantifiers. -/
inductive SetForm : Type where
  | eq : Nat → Nat → SetForm
  | mem : Nat → Nat → SetForm
  | bot : SetForm
  | imp : SetForm → SetForm → SetForm
  | and : SetForm → SetForm → SetForm
  | or : SetForm → SetForm → SetForm
  | all : SetForm → SetForm
  | ex : SetForm → SetForm
  | ball : Nat → SetForm → SetForm
  | bex : Nat → SetForm → SetForm
  deriving DecidableEq

/-- A formula is `Δ₀` (bounded) if it contains no unbounded quantifiers `all` or `ex`. -/
def IsDelta0 : SetForm → Prop
  | .eq _ _ => True
  | .mem _ _ => True
  | .bot => True
  | .imp φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .and φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .or φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .all _ => False
  | .ex _ => False
  | .ball _ φ => IsDelta0 φ
  | .bex _ φ => IsDelta0 φ

/-- A formula is `Σ₁` if it is a (possibly empty) existential prefix over a `Δ₀` formula. -/
def IsSigma1 : SetForm → Prop
  | .ex φ => IsSigma1 φ
  | φ => IsDelta0 φ

/-- A first-order structure `(Dom, mem)` for the language of set theory. -/
structure SetModel where
  Dom : Type
  mem : Dom → Dom → Prop

/-- Extend a variable assignment by binding de Bruijn index `0` to `a`. -/
def extendEnv {α : Type} (ρ : Nat → α) (a : α) : Nat → α
  | 0 => a
  | i + 1 => ρ i

/-- Tarski satisfaction of `SetForm` in a set-theoretic structure `M`. -/
def Sat (M : SetModel) (ρ : Nat → M.Dom) : SetForm → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => M.mem (ρ i) (ρ j)
  | .bot => False
  | .imp φ ψ => Sat M ρ φ → Sat M ρ ψ
  | .and φ ψ => Sat M ρ φ ∧ Sat M ρ ψ
  | .or φ ψ => Sat M ρ φ ∨ Sat M ρ ψ
  | .all φ => ∀ a : M.Dom, Sat M (extendEnv ρ a) φ
  | .ex φ => ∃ a : M.Dom, Sat M (extendEnv ρ a) φ
  | .ball i φ => ∀ a : M.Dom, M.mem a (ρ i) → Sat M (extendEnv ρ a) φ
  | .bex i φ => ∃ a : M.Dom, M.mem a (ρ i) ∧ Sat M (extendEnv ρ a) φ

/-- A class `C` is first-order definable (with parameters) in `M`. -/
def IsDefinableClass (M : SetModel) (C : M.Dom → Prop) : Prop :=
  ∃ (φ : SetForm) (ρ : Nat → M.Dom), ∀ x : M.Dom, C x ↔ Sat M (extendEnv ρ x) φ

/-- A class `C` is `Δ₀`-definable (with parameters) in `M`. -/
def IsDelta0Class (M : SetModel) (C : M.Dom → Prop) : Prop :=
  ∃ (φ : SetForm) (ρ : Nat → M.Dom), IsDelta0 φ ∧ ∀ x : M.Dom, C x ↔ Sat M (extendEnv ρ x) φ

/-- A class `C` is `Σ₁`-definable (with parameters) in `M`. -/
def IsSigma1Class (M : SetModel) (C : M.Dom → Prop) : Prop :=
  ∃ (φ : SetForm) (ρ : Nat → M.Dom), IsSigma1 φ ∧ ∀ x : M.Dom, C x ↔ Sat M (extendEnv ρ x) φ

/-- A class `C` is coextensive with a set in `M`. -/
def IsSet (M : SetModel) (C : M.Dom → Prop) : Prop :=
  ∃ s : M.Dom, ∀ x : M.Dom, M.mem x s ↔ C x

/-- A class `C` is a proper class in `M` if it is definable and not coextensive with any set. -/
def IsProperClass (M : SetModel) (C : M.Dom → Prop) : Prop :=
  IsDefinableClass M C ∧ ¬ IsSet M C

/-- A class `C` is bounded in `M` if it is contained in some set `b ∈ M`. -/
def IsBoundedClass (M : SetModel) (C : M.Dom → Prop) : Prop :=
  ∃ b : M.Dom, ∀ x : M.Dom, C x → M.mem x b

/-- Axiom of Extensionality. -/
def SatisfiesExt (M : SetModel) : Prop :=
  ∀ x y : M.Dom, (∀ z : M.Dom, M.mem z x ↔ M.mem z y) → x = y

/-- Axiom of Empty Set. -/
def SatisfiesEmpty (M : SetModel) : Prop :=
  ∃ e : M.Dom, ∀ z : M.Dom, ¬ M.mem z e

/-- Axiom of Pairing. -/
def SatisfiesPairing (M : SetModel) : Prop :=
  ∀ a b : M.Dom, ∃ p : M.Dom, ∀ z : M.Dom, M.mem z p ↔ z = a ∨ z = b

/-- Axiom of Union. -/
def SatisfiesUnion (M : SetModel) : Prop :=
  ∀ a : M.Dom, ∃ u : M.Dom, ∀ z : M.Dom, M.mem z u ↔ ∃ y : M.Dom, M.mem y a ∧ M.mem z y

/-- Axiom of Power Set. -/
def SatisfiesPowerSet (M : SetModel) : Prop :=
  ∀ a : M.Dom, ∃ p : M.Dom, ∀ z : M.Dom, M.mem z p ↔ ∀ u : M.Dom, M.mem u z → M.mem u a

/-- Zermelo's Axiom of Infinity (a set containing `∅` and closed under `x ↦ {x}`). -/
def SatisfiesInfinity (M : SetModel) : Prop :=
  ∃ w : M.Dom,
    (∃ e : M.Dom, M.mem e w ∧ ∀ z : M.Dom, ¬ M.mem z e) ∧
    (∀ x : M.Dom, M.mem x w → ∃ s : M.Dom, M.mem s w ∧ ∀ z : M.Dom, M.mem z s ↔ z = x)

/-- Bounded (`Δ₀`) Separation Axiom Scheme. -/
def SatisfiesDelta0Sep (M : SetModel) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → M.Dom) (b : M.Dom), IsDelta0 φ →
    ∃ s : M.Dom, ∀ x : M.Dom, M.mem x s ↔ M.mem x b ∧ Sat M (extendEnv ρ x) φ

/-- Full Separation Axiom Scheme (Zermelo Set Theory). -/
def SatisfiesFullSep (M : SetModel) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → M.Dom) (b : M.Dom),
    ∃ s : M.Dom, ∀ x : M.Dom, M.mem x s ↔ M.mem x b ∧ Sat M (extendEnv ρ x) φ

/-- Axiom Scheme of Replacement. -/
def SatisfiesReplacement (M : SetModel) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → M.Dom) (a : M.Dom),
    (∀ x : M.Dom, M.mem x a → ∃ y : M.Dom, Sat M (extendEnv (extendEnv ρ x) y) φ ∧
      ∀ y' : M.Dom, Sat M (extendEnv (extendEnv ρ x) y') φ → y' = y) →
    ∃ b : M.Dom, ∀ y : M.Dom, M.mem y b ↔ ∃ x : M.Dom, M.mem x a ∧ Sat M (extendEnv (extendEnv ρ x) y) φ

/-! ## Concrete Cumulative Universe `V_{ω+ω}` (`ZModel`) and Bounded Submodel (`BZModel`) -/

/-- Stages of the cumulative hierarchy above the Zermelo natural numbers. -/
abbrev Stage : Nat → Type
  | 0 => Nat
  | n + 1 => Stage n → Prop

/-- Canonical cumulative embedding `Stage n ↪ Stage (n + 1)`. -/
def embStage : (n : Nat) → Stage n → Stage (n + 1)
  | 0, k => fun m => m + 1 = k
  | n + 1, s => fun y => ∃ x : Stage n, embStage n x = y ∧ s x

/-- One-step identification between `Stage n` and `Stage (n + 1)`. -/
inductive VStep : (Σ n : Nat, Stage n) → (Σ n : Nat, Stage n) → Prop where
  | step (n : Nat) (x : Stage n) : VStep ⟨n, x⟩ ⟨n + 1, embStage n x⟩

/-- Direct limit `V_{ω+ω}` of `Stage n`. -/
def VObj : Type := Quot VStep

/-- Canonical constructor for elements of `VObj`. -/
def mkV (n : Nat) (x : Stage n) : VObj := Quot.mk VStep ⟨n, x⟩

/-- Membership relation on `VObj`. -/
def memV (a b : VObj) : Prop :=
  ∃ (n : Nat) (x : Stage n) (s : Stage (n + 1)), a = mkV n x ∧ b = mkV (n + 1) s ∧ s x

/-- Concrete Zermelo set theory model `ZModel = (V_{ω+ω}, ∈)`. -/
def ZModel : SetModel where
  Dom := VObj
  mem := memV

/-- The `n`-th Zermelo natural number (`0 = ∅`, `n + 1 = {n}`) in `VObj`. -/
def zNatV (n : Nat) : VObj := mkV 0 n

/-- The set `ω` of all Zermelo natural numbers in `VObj`. -/
def omegaV : VObj := mkV 1 (fun _ => True)

/-- The cofinal tail `{zNatV n | n ≥ N}` of `ω`. -/
def cofinOmegaV (N : Nat) : VObj := mkV 1 (fun n => N ≤ n)

/-- The unordered pair `{zNatV (2*k), zNatV m}` at Stage 1. -/
def pairNatStage1 (k m : Nat) : Stage 1 := fun u => u = 2 * k ∨ u = m

/-- The witness set `W_k(N) = {{zNatV (2*k), zNatV m} | 2*k < m ∧ N ≤ m}` at Stage 2. -/
def cofinWV (k N : Nat) : VObj :=
  mkV 2 (fun s => ∃ m : Nat, 2 * k < m ∧ N ≤ m ∧ s = pairNatStage1 k m)

/-- The class of finitely iterated power sets of `ω` in `ZModel`. -/
inductive IterPowOmega : VObj → Prop where
  | base : IterPowOmega omegaV
  | step {a p : VObj} : IterPowOmega a → (∀ z : VObj, memV z p ↔ ∀ u : VObj, memV u z → memV u a) → IterPowOmega p

/-- Transitive subuniverse of `VObj` forming our Bounded Zermelo model `BZModel`. -/
inductive InBZ : VObj → Prop where
  | zNat (n : Nat) : InBZ (zNatV n)
  | cofinOmega (N : Nat) : InBZ (cofinOmegaV N)
  | cofinW (k N : Nat) : InBZ (cofinWV k N)
  | single {a s : VObj} : InBZ a → (∀ z : VObj, memV z s ↔ z = a) → InBZ s
  | union {a b u : VObj} : InBZ a → InBZ b → (∀ z : VObj, memV z u ↔ memV z a ∨ memV z b) → InBZ u

/-- Concrete Bounded Zermelo set theory model `BZModel ⊆ ZModel`. -/
def BZModel : SetModel where
  Dom := { v : VObj // InBZ v }
  mem := fun a b => memV a.val b.val

/-- The class of even Zermelo natural numbers in `BZModel`. -/
def evenClass (x : BZModel.Dom) : Prop :=
  ∃ k : Nat, x.val = zNatV (2 * k)

/-- Main theorem establishing the three-tier hierarchy of proper classes across ZFC, Z, and BZ (`mo-320236`). -/
theorem main :
    -- 1. General laws for Full Separation (Z), Δ₀-Separation (BZ), and Replacement (ZFC)
    (∀ (M : SetModel), SatisfiesFullSep M →
      (∀ C : M.Dom → Prop, IsDefinableClass M C → IsBoundedClass M C → IsSet M C) ∧
      (∀ C : M.Dom → Prop, IsProperClass M C ↔ IsDefinableClass M C ∧ ¬ IsBoundedClass M C))
    ∧ (∀ (M : SetModel), SatisfiesDelta0Sep M →
        ∀ C : M.Dom → Prop, IsDelta0Class M C → IsBoundedClass M C → IsSet M C)
    ∧ (∀ (M : SetModel), SatisfiesReplacement M →
        ∀ (φ : SetForm) (ρ : Nat → M.Dom) (a : M.Dom),
          (∀ x : M.Dom, M.mem x a → ∃ y : M.Dom, Sat M (extendEnv (extendEnv ρ x) y) φ ∧
            ∀ y' : M.Dom, Sat M (extendEnv (extendEnv ρ x) y') φ → y' = y) →
          IsSet M (fun y => ∃ x : M.Dom, M.mem x a ∧ Sat M (extendEnv (extendEnv ρ x) y) φ))
    -- 2. Concrete Zermelo model `ZModel = V_{ω+ω}`: Full Separation holds, countable proper class exists, Replacement fails
    ∧ (SatisfiesExt ZModel ∧ SatisfiesEmpty ZModel ∧ SatisfiesPairing ZModel ∧
       SatisfiesUnion ZModel ∧ SatisfiesPowerSet ZModel ∧ SatisfiesInfinity ZModel ∧
       SatisfiesFullSep ZModel)
    ∧ (IsDefinableClass ZModel IterPowOmega ∧ IsProperClass ZModel IterPowOmega ∧
       ¬ IsBoundedClass ZModel IterPowOmega ∧ ¬ SatisfiesReplacement ZModel)
    -- 3. Concrete Bounded Zermelo model `BZModel`: Δ₀-Separation holds, yet `evenClass ⊆ ω` is a Σ₁-definable bounded proper class
    ∧ (SatisfiesExt BZModel ∧ SatisfiesEmpty BZModel ∧ SatisfiesPairing BZModel ∧
       SatisfiesUnion BZModel ∧ SatisfiesInfinity BZModel ∧ SatisfiesDelta0Sep BZModel)
    ∧ (IsSigma1Class BZModel evenClass ∧ IsBoundedClass BZModel evenClass ∧
       IsProperClass BZModel evenClass ∧ ¬ SatisfiesFullSep BZModel) := by
  sorry

end OMA.S_mo_320236
