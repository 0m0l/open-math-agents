import Mathlib.Init

/-!
# MathOverflow 403024: Σₙ-Complete Sets in the Lévy Hierarchy

This file formalizes the Lévy hierarchy of formulas in the first-order language
of set theory `L_∈ = {∈, =}` over arbitrary models of `ZF` (without Choice, and
allowing non-standard `ω`), together with `Δ₀`-definable many-one reducibility
and `Σₙ`/`Πₙ`-completeness.

The main theorem `OMA.S_mo_403024.main` establishes five results uniformly
across all models `M` of `ZF`:
1. **Model-independent `Σₙ`- and `Πₙ`-complete truth predicates (`n ≥ 1`)**:
   for every standard `n ≥ 1`, there exist fixed, parameter-free formulas
   `satS : SigmaForm n` and `satP : PiForm n` that define the `Σₙ`- and
   `Πₙ`-satisfaction classes in every `ZFModel` `M`, and are many-one
   `Σₙ`-complete and `Πₙ`-complete respectively under `Δ₀`-definable
   reductions.
2. **`Δ₀`-truth is `Δ₁` (`Σ₁ ∩ Π₁`)**: there exist fixed, parameter-free
   `Σ₁` and `Π₁` formulas uniformly defining `Δ₀`-satisfaction in every
   `ZFModel` `M`.
3. **Strict Lévy hierarchy / non-collapse (`n ≥ 1`)**: in every `ZFModel` `M`,
   no `Σₙ`-complete class is `Πₙ`-definable, no `Πₙ`-complete class is
   `Σₙ`-definable, and the hierarchy strictly ascends at every level `n ≥ 1`.
4. **`n = 0` obstruction**: in every `ZFModel` `M`, no `Δ₀`-definable binary
   relation can be universal for all `Δ₀`-definable classes.
5. **Tarski–Lévy / non-standard `ω` obstruction**: in every `ZFModel` `M`, no
   class that is simultaneously `Σₖ`-hard for all standard `k ≥ 1` (such as a
   full truth class or a non-standard `Σ_c` truth class) can be `Σₘ`-definable
   or `Πₘ`-definable for any standard `m : Nat`.
-/

namespace OMA.S_mo_403024

/-! ## Section 1: First-Order Syntax of the Lévy Hierarchy -/

/-- Bounded (`Δ₀`) formulas in the pure language of set theory `{∈, =}` using
de Bruijn indices. `bex b φ` denotes `∃ x ∈ v_b, φ` where the bound variable
`x` is index `0` inside `φ` and outer variable `v_k` shifts to `v_{k+1}`. -/
inductive Delta0Form : Type where
  | mem (i j : Nat) : Delta0Form
  | eq (i j : Nat) : Delta0Form
  | bot : Delta0Form
  | imp (φ ψ : Delta0Form) : Delta0Form
  | bex (b : Nat) (φ : Delta0Form) : Delta0Form

mutual
  /-- Lévy `Σₙ` formulas: `Σ₀ = Δ₀`, and `Σ_{n+1}` consists of finite
  existential quantifier blocks `∃ x₁ ... ∃ x_k, ψ` over `Πₙ` matrices. -/
  inductive SigmaForm : Nat → Type where
    | base (φ : Delta0Form) : SigmaForm 0
    | ofPi {n : Nat} (ψ : PiForm n) : SigmaForm (n + 1)
    | ex {n : Nat} (φ : SigmaForm (n + 1)) : SigmaForm (n + 1)

  /-- Lévy `Πₙ` formulas: `Π₀ = Δ₀`, and `Π_{n+1}` consists of finite
  universal quantifier blocks `∀ x₁ ... ∀ x_k, φ` over `Σₙ` matrices. -/
  inductive PiForm : Nat → Type where
    | base (φ : Delta0Form) : PiForm 0
    | ofSigma {n : Nat} (φ : SigmaForm n) : PiForm (n + 1)
    | all {n : Nat} (ψ : PiForm (n + 1)) : PiForm (n + 1)
end

/-! ## Section 2: Semantics and Models of ZF (Without Choice) -/

/-- Prepend a value `x` at de Bruijn index `0` of an environment `env`. -/
def consEnv {M : Type} (x : M) (env : Nat → M) : Nat → M
  | 0 => x
  | k + 1 => env k

/-- Satisfaction of a `Δ₀` formula in a set structure `(M, mem)`. -/
def evalDelta0 {M : Type} (mem : M → M → Prop) : (Nat → M) → Delta0Form → Prop
  | env, .mem i j => mem (env i) (env j)
  | env, .eq i j => env i = env j
  | _, .bot => False
  | env, .imp φ ψ => evalDelta0 mem env φ → evalDelta0 mem env ψ
  | env, .bex b φ => ∃ x : M, mem x (env b) ∧ evalDelta0 mem (consEnv x env) φ

mutual
  /-- Satisfaction of a `Σₙ` formula in `(M, mem)`. -/
  def evalSigma {M : Type} (mem : M → M → Prop) :
      ∀ {n : Nat}, (Nat → M) → SigmaForm n → Prop
    | 0, env, .base φ => evalDelta0 mem env φ
    | _ + 1, env, .ofPi ψ => evalPi mem env ψ
    | _ + 1, env, .ex φ => ∃ x : M, evalSigma mem (consEnv x env) φ

  /-- Satisfaction of a `Πₙ` formula in `(M, mem)`. -/
  def evalPi {M : Type} (mem : M → M → Prop) :
      ∀ {n : Nat}, (Nat → M) → PiForm n → Prop
    | 0, env, .base φ => evalDelta0 mem env φ
    | _ + 1, env, .ofSigma φ => evalSigma mem env φ
    | _ + 1, env, .all ψ => ∀ x : M, evalPi mem (consEnv x env) ψ
end

/-- A first-order model of `ZF` (without Choice, allowing non-standard `ω`),
equipped with Extensionality, Empty Set, Pairing, Union, `Δ₀`-Separation, and
first-order Lévy Collection. -/
structure ZFModel where
  Carrier : Type
  mem : Carrier → Carrier → Prop
  ext : ∀ x y : Carrier, (∀ z : Carrier, mem z x ↔ mem z y) → x = y
  empty : Carrier
  empty_spec : ∀ z : Carrier, ¬ mem z empty
  pair : Carrier → Carrier → Carrier
  pair_spec : ∀ z x y : Carrier, mem z (pair x y) ↔ z = x ∨ z = y
  union : Carrier → Carrier
  union_spec : ∀ z x : Carrier, mem z (union x) ↔ ∃ y : Carrier, mem y x ∧ mem z y
  sepDelta0 : ∀ (φ : Delta0Form) (env : Nat → Carrier) (a : Carrier),
    ∃ s : Carrier, ∀ x : Carrier, mem x s ↔ mem x a ∧ evalDelta0 mem (consEnv x env) φ
  collection : ∀ {n : Nat} (φ : SigmaForm n) (env : Nat → Carrier) (a : Carrier),
    (∀ x : Carrier, mem x a → ∃ y : Carrier, evalSigma mem (consEnv y (consEnv x env)) φ) →
    ∃ b : Carrier, ∀ x : Carrier, mem x a →
      ∃ y : Carrier, mem y b ∧ evalSigma mem (consEnv y (consEnv x env)) φ

/-! ## Section 3: Kuratowski Pairs, Finite Ordinals, and Gödel Coding in `M` -/

/-- Kuratowski ordered pair `⟨x, y⟩ = {{x}, {x, y}}` in `M`. -/
def op (M : ZFModel) (x y : M.Carrier) : M.Carrier :=
  M.pair (M.pair x x) (M.pair x y)

/-- Von Neumann successor `x ∪ {x}` in `M`. -/
def vSucc (M : ZFModel) (x : M.Carrier) : M.Carrier :=
  M.union (M.pair x (M.pair x x))

/-- Standard von Neumann finite ordinal `n̄ ∈ M`. -/
def natCode (M : ZFModel) : Nat → M.Carrier
  | 0 => M.empty
  | n + 1 => vSucc M (natCode M n)

/-- Environment `consEnv x (fun _ => p)` encoded in `M` as `⟨{(0, x)}, p⟩`
(finite assignment `0 ↦ x` paired with default tail parameter `p`). -/
def pairEnv (M : ZFModel) (x p : M.Carrier) : M.Carrier :=
  op M (M.pair (op M (natCode M 0) x) (op M (natCode M 0) x)) p

/-- Gödel coding of `Δ₀` formulas inside `M`. -/
def codeDelta0 (M : ZFModel) : Delta0Form → M.Carrier
  | .mem i j => op M (natCode M 0) (op M (natCode M i) (natCode M j))
  | .eq i j => op M (natCode M 1) (op M (natCode M i) (natCode M j))
  | .bot => op M (natCode M 2) (natCode M 0)
  | .imp φ ψ => op M (natCode M 3) (op M (codeDelta0 M φ) (codeDelta0 M ψ))
  | .bex b φ => op M (natCode M 4) (op M (natCode M b) (codeDelta0 M φ))

/-- Number of leading existential quantifiers in a `Σ_{n+1}` formula. -/
def numEx : ∀ {n : Nat}, SigmaForm (n + 1) → Nat
  | _, .ofPi _ => 0
  | _, .ex φ => numEx φ + 1

/-- The `Πₙ` matrix underneath the leading existential quantifiers of a `Σ_{n+1}` formula. -/
def matrixSigma : ∀ {n : Nat}, SigmaForm (n + 1) → PiForm n
  | _, .ofPi ψ => ψ
  | _, .ex φ => matrixSigma φ

/-- Number of leading universal quantifiers in a `Π_{n+1}` formula. -/
def numAll : ∀ {n : Nat}, PiForm (n + 1) → Nat
  | _, .ofSigma _ => 0
  | _, .all ψ => numAll ψ + 1

/-- The `Σₙ` matrix underneath the leading universal quantifiers of a `Π_{n+1}` formula. -/
def matrixPi : ∀ {n : Nat}, PiForm (n + 1) → SigmaForm n
  | _, .ofSigma φ => φ
  | _, .all ψ => matrixPi ψ

mutual
  /-- Gödel coding of `Σₙ` formulas inside `M`. -/
  def codeSigma (M : ZFModel) : ∀ {n : Nat}, SigmaForm n → M.Carrier
    | 0, .base φ => codeDelta0 M φ
    | _ + 1, φ => op M (natCode M (numEx φ)) (codePi M (matrixSigma φ))

  /-- Gödel coding of `Πₙ` formulas inside `M`. -/
  def codePi (M : ZFModel) : ∀ {n : Nat}, PiForm n → M.Carrier
    | 0, .base φ => codeDelta0 M φ
    | _ + 1, ψ => op M (natCode M (numAll ψ)) (codeSigma M (matrixPi ψ))
end

/-! ## Section 4: Definability, `Δ₀` Many-One Reducibility, and Completeness -/

/-- A unary class `A` on `M` is `Δ₀`-definable (with a parameter `p ∈ M`). -/
def IsDelta0Def (M : ZFModel) (A : M.Carrier → Prop) : Prop :=
  ∃ (φ : Delta0Form) (p : M.Carrier),
    ∀ x : M.Carrier, A x ↔ evalDelta0 M.mem (consEnv x (fun _ => p)) φ

/-- A unary class `A` on `M` is `Σₙ`-definable (with a parameter `p ∈ M`). -/
def IsSigmaDef (M : ZFModel) (n : Nat) (A : M.Carrier → Prop) : Prop :=
  ∃ (φ : SigmaForm n) (p : M.Carrier),
    ∀ x : M.Carrier, A x ↔ evalSigma M.mem (consEnv x (fun _ => p)) φ

/-- A unary class `A` on `M` is `Πₙ`-definable (with a parameter `p ∈ M`). -/
def IsPiDef (M : ZFModel) (n : Nat) (A : M.Carrier → Prop) : Prop :=
  ∃ (ψ : PiForm n) (p : M.Carrier),
    ∀ x : M.Carrier, A x ↔ evalPi M.mem (consEnv x (fun _ => p)) ψ

/-- `A` many-one reduces to `B` via a `Δ₀`-definable total function `f : M → M`. -/
def Delta0ManyOneReduces (M : ZFModel) (A B : M.Carrier → Prop) : Prop :=
  ∃ (f : M.Carrier → M.Carrier) (G : Delta0Form) (p : M.Carrier),
    (∀ x y : M.Carrier, evalDelta0 M.mem (consEnv y (consEnv x (fun _ => p))) G ↔ y = f x) ∧
    (∀ x : M.Carrier, A x ↔ B (f x))

/-- `U` is many-one `Σₙ`-complete in `M`: `U` is `Σₙ`-definable and every
`Σₙ`-definable class `Δ₀`-many-one reduces to `U`. -/
def IsSigmaComplete (M : ZFModel) (n : Nat) (U : M.Carrier → Prop) : Prop :=
  IsSigmaDef M n U ∧ ∀ A : M.Carrier → Prop, IsSigmaDef M n A → Delta0ManyOneReduces M A U

/-- `U` is many-one `Πₙ`-complete in `M`: `U` is `Πₙ`-definable and every
`Πₙ`-definable class `Δ₀`-many-one reduces to `U`. -/
def IsPiComplete (M : ZFModel) (n : Nat) (U : M.Carrier → Prop) : Prop :=
  IsPiDef M n U ∧ ∀ A : M.Carrier → Prop, IsPiDef M n A → Delta0ManyOneReduces M A U

/-- A binary relation `U(c, x)` on `M` is `Δ₀`-universal if it is `Δ₀`-definable
and indexes every `Δ₀`-definable unary class on `M`. -/
def IsDelta0Universal (M : ZFModel) (U : M.Carrier → M.Carrier → Prop) : Prop :=
  (∃ (φ : Delta0Form) (p : M.Carrier),
    ∀ c x : M.Carrier, U c x ↔ evalDelta0 M.mem (consEnv x (consEnv c (fun _ => p))) φ) ∧
  (∀ A : M.Carrier → Prop, IsDelta0Def M A → ∃ c : M.Carrier, ∀ x : M.Carrier, A x ↔ U c x)

/-! ## Section 5: Main Theorem -/

/-- **Main Theorem (MO 403024: `Σₙ`-Complete Sets in the Lévy Hierarchy)**.

Uniformly across all models `M : ZFModel` (without Choice, allowing non-standard `ω`):
1. For every standard `n ≥ 1`, there exist fixed, parameter-free formulas
   `satS : SigmaForm (n + 1)` and `satP : PiForm (n + 1)` defining the exact
   `Σ_{n+1}`- and `Π_{n+1}`-satisfaction classes in every `ZFModel` `M`, which
   are respectively many-one `Σ_{n+1}`-complete and `Π_{n+1}`-complete under
   `Δ₀`-definable reductions.
2. There exist fixed, parameter-free `Σ₁` and `Π₁` formulas uniformly defining
   `Δ₀`-satisfaction in every `ZFModel` `M` (`Δ₀`-truth is `Δ₁`).
3. For every `n ≥ 1` and every `ZFModel` `M`: no `Σₙ`-complete class is
   `Πₙ`-definable, no `Πₙ`-complete class is `Σₙ`-definable, and the Lévy
   hierarchy strictly ascends (`Σₙ ⊆ Σ_{n+1}`, `Πₙ ⊆ Σ_{n+1}`, `Σₙ ≠ Πₙ`).
4. At level `0`, no `Δ₀`-definable binary relation can be `Δ₀`-universal.
5. No class that is simultaneously `Σₖ`-hard for all standard `k ≥ 1` can be
   `Σₘ`- or `Πₘ`-definable for any standard `m : Nat`. -/
theorem main :
    -- (1) Uniform model-independent Σ_{n+1}- and Π_{n+1}-complete truth predicates
    (∀ n : Nat,
      ∃ (satS : SigmaForm (n + 1)) (satP : PiForm (n + 1)),
        ∀ M : ZFModel,
          let U_S : M.Carrier → Prop := fun z => evalSigma M.mem (fun _ => z) satS
          let U_P : M.Carrier → Prop := fun z => evalPi M.mem (fun _ => z) satP
          (∀ (φ : SigmaForm (n + 1)) (x p : M.Carrier),
            U_S (op M (codeSigma M φ) (pairEnv M x p)) ↔
              evalSigma M.mem (consEnv x (fun _ => p)) φ) ∧
          IsSigmaComplete M (n + 1) U_S ∧
          (∀ (ψ : PiForm (n + 1)) (x p : M.Carrier),
            U_P (op M (codePi M ψ) (pairEnv M x p)) ↔
              evalPi M.mem (consEnv x (fun _ => p)) ψ) ∧
          IsPiComplete M (n + 1) U_P) ∧
    -- (2) Δ₀-truth is uniformly Δ₁ (both Σ₁ and Π₁) across all models of ZF
    (∃ (sat0S : SigmaForm 1) (sat0P : PiForm 1),
      ∀ (M : ZFModel) (φ : Delta0Form) (x p : M.Carrier),
        (evalSigma M.mem (fun _ => op M (codeDelta0 M φ) (pairEnv M x p)) sat0S ↔
          evalDelta0 M.mem (consEnv x (fun _ => p)) φ) ∧
        (evalPi M.mem (fun _ => op M (codeDelta0 M φ) (pairEnv M x p)) sat0P ↔
          evalDelta0 M.mem (consEnv x (fun _ => p)) φ)) ∧
    -- (3) Strict Lévy hierarchy and non-collapse at every level n ≥ 1
    (∀ (M : ZFModel) (n : Nat),
      (∀ U : M.Carrier → Prop, IsSigmaComplete M (n + 1) U → ¬ IsPiDef M (n + 1) U) ∧
      (∀ U : M.Carrier → Prop, IsPiComplete M (n + 1) U → ¬ IsSigmaDef M (n + 1) U) ∧
      (∀ A : M.Carrier → Prop, IsSigmaDef M n A → IsSigmaDef M (n + 1) A) ∧
      (∀ A : M.Carrier → Prop, IsPiDef M n A → IsSigmaDef M (n + 1) A) ∧
      (∃ A : M.Carrier → Prop, IsSigmaDef M (n + 1) A ∧ ¬ IsPiDef M (n + 1) A)) ∧
    -- (4) No Δ₀-universal class at level 0
    (∀ (M : ZFModel) (U : M.Carrier → M.Carrier → Prop), ¬ IsDelta0Universal M U) ∧
    -- (5) Tarski–Lévy / non-standard ω obstruction
    (∀ (M : ZFModel) (U : M.Carrier → Prop),
      (∀ (k : Nat) (A : M.Carrier → Prop),
        IsSigmaDef M (k + 1) A → Delta0ManyOneReduces M A U) →
      ∀ m : Nat, ¬ IsSigmaDef M m U ∧ ¬ IsPiDef M m U) := by
  sorry

end OMA.S_mo_403024
