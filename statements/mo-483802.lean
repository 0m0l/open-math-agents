import Mathlib

/-!
# MO 483802: Interpretability strength of separation + reflection without transitivity

Source: https://mathoverflow.net/questions/483802

Let `T` be the first-order theory in the language `{∈}` (with equality) axiomatized by:
- Separation: `∀ a p⃗, ∃ u, ∀ x, x ∈ u ↔ x ∈ a ∧ φ(x, a, p⃗)` (where `u` is not free in `φ`);
- Reflection without transitivity: `∀ p⃗, φ(p⃗) → ∃ u, φ^u(p⃗)` (where `u` is not free in `φ`,
  and `φ^u` bounds every quantifier in `φ` to `u`: `(∀ x, ψ)^u ↔ ∀ x ∈ u, ψ^u` and
  `(∃ x, ψ)^u ↔ ∃ x ∈ u, ψ^u`).

Question: What is the interpretability strength of `T`? Is it as strong as or strictly weaker
than second-order arithmetic `Z₂`?

We formalize both:
1. `T` is at least as strong as full second-order arithmetic `Z₂`: there is a uniform first-order
   parametric interpretation of `Z₂` in `T` (every model of `T` contains parameters satisfying a
   fixed first-order condition, and for every such parameter tuple, fixed first-order formulas in
   `{∈}` interpret a model of full `Z₂`).
2. `T` is interpretable (parameter-free, over the set sort) in `Z₂ + Σ¹_∞-DC₀`, which has the
   same consistency/interpretability strength as `Z₂`.
-/

namespace OMA.S_mo_483802

/-- First-order formulas in the language `{∈}` with `n` free variables (de Bruijn indices). -/
inductive MemFormula : ℕ → Type
  | eq {n : ℕ} : Fin n → Fin n → MemFormula n
  | mem {n : ℕ} : Fin n → Fin n → MemFormula n
  | bot {n : ℕ} : MemFormula n
  | imp {n : ℕ} : MemFormula n → MemFormula n → MemFormula n
  | all {n : ℕ} : MemFormula (n + 1) → MemFormula n

/-- Insert an unused free variable at de Bruijn index `k`. -/
def MemFormula.weaken : ∀ {n : ℕ}, Fin (n + 1) → MemFormula n → MemFormula (n + 1)
  | _, k, .eq i j => .eq (k.succAbove i) (k.succAbove j)
  | _, k, .mem i j => .mem (k.succAbove i) (k.succAbove j)
  | _, _, .bot => .bot
  | _, k, .imp φ ψ => .imp (φ.weaken k) (ψ.weaken k)
  | _, k, .all φ => .all (φ.weaken k.succ)

/-- Relativization `φ^u`: bound every quantifier in `φ` to variable `u`. -/
def MemFormula.relativize : ∀ {n : ℕ}, Fin n → MemFormula n → MemFormula n
  | _, _, .eq i j => .eq i j
  | _, _, .mem i j => .mem i j
  | _, _, .bot => .bot
  | _, u, .imp φ ψ => .imp (φ.relativize u) (ψ.relativize u)
  | _, u, .all φ => .all (.imp (.mem 0 u.succ) (φ.relativize u.succ))

/-- Tarski satisfaction for `MemFormula` in a structure `(M, R)`. -/
def evalMem {M : Type*} (R : M → M → Prop) : ∀ {n : ℕ}, MemFormula n → (Fin n → M) → Prop
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .mem i j, ρ => R (ρ i) (ρ j)
  | _, .bot, _ => False
  | _, .imp φ ψ, ρ => evalMem R φ ρ → evalMem R ψ ρ
  | _, .all φ, ρ => ∀ x : M, evalMem R φ (Fin.cons x ρ)

/-- The axiom schema of separation in `{∈}`. -/
def HasSeparation {M : Type*} (R : M → M → Prop) : Prop :=
  ∀ (n : ℕ) (φ : MemFormula (n + 2)) (a : M) (ρ : Fin n → M),
    ∃ u : M, ∀ x : M, R x u ↔ R x a ∧ evalMem R φ (Fin.cons x (Fin.cons a ρ))

/-- The axiom schema of non-transitive reflection `φ → ∃ u, φ^u` in `{∈}`. -/
def HasReflection {M : Type*} (R : M → M → Prop) : Prop :=
  ∀ (n : ℕ) (φ : MemFormula n) (ρ : Fin n → M),
    evalMem R φ ρ → ∃ u : M, evalMem R ((φ.weaken 0).relativize 0) (Fin.cons u ρ)

/-- `(M, R)` is a model of the MO 483802 theory `T`. -/
def ModelsT {M : Type*} (R : M → M → Prop) : Prop :=
  HasSeparation R ∧ HasReflection R

/-- First-order number terms in the language `L₂` of second-order arithmetic. -/
inductive Z2Term (n : ℕ) : Type
  | var : Fin n → Z2Term n
  | zero : Z2Term n
  | succ : Z2Term n → Z2Term n
  | add : Z2Term n → Z2Term n → Z2Term n
  | mul : Z2Term n → Z2Term n → Z2Term n

/-- Two-sorted formulas of second-order arithmetic `L₂` with `n` number and `k` set free vars. -/
inductive Z2Formula : ℕ → ℕ → Type
  | eqN {n k : ℕ} : Z2Term n → Z2Term n → Z2Formula n k
  | mem {n k : ℕ} : Z2Term n → Fin k → Z2Formula n k
  | bot {n k : ℕ} : Z2Formula n k
  | imp {n k : ℕ} : Z2Formula n k → Z2Formula n k → Z2Formula n k
  | allN {n k : ℕ} : Z2Formula (n + 1) k → Z2Formula n k
  | allS {n k : ℕ} : Z2Formula n (k + 1) → Z2Formula n k

/-- A two-sorted structure for the language `L₂` of second-order arithmetic. -/
structure Z2Struct where
  N : Type
  S : Type
  zero : N
  succ : N → N
  add : N → N → N
  mul : N → N → N
  mem : N → S → Prop

/-- Evaluation of `Z2Term` in a `Z2Struct`. -/
def evalZ2Term (Z : Z2Struct) {n : ℕ} : Z2Term n → (Fin n → Z.N) → Z.N
  | .var i, ρN => ρN i
  | .zero, _ => Z.zero
  | .succ t, ρN => Z.succ (evalZ2Term Z t ρN)
  | .add t₁ t₂, ρN => Z.add (evalZ2Term Z t₁ ρN) (evalZ2Term Z t₂ ρN)
  | .mul t₁ t₂, ρN => Z.mul (evalZ2Term Z t₁ ρN) (evalZ2Term Z t₂ ρN)

/-- Tarski satisfaction for `Z2Formula` in a `Z2Struct`. -/
def evalZ2 (Z : Z2Struct) :
    ∀ {n k : ℕ}, Z2Formula n k → (Fin n → Z.N) → (Fin k → Z.S) → Prop
  | _, _, .eqN t₁ t₂, ρN, _ => evalZ2Term Z t₁ ρN = evalZ2Term Z t₂ ρN
  | _, _, .mem t X, ρN, ρS => Z.mem (evalZ2Term Z t ρN) (ρS X)
  | _, _, .bot, _, _ => False
  | _, _, .imp φ ψ, ρN, ρS => evalZ2 Z φ ρN ρS → evalZ2 Z ψ ρN ρS
  | _, _, .allN φ, ρN, ρS => ∀ x : Z.N, evalZ2 Z φ (Fin.cons x ρN) ρS
  | _, _, .allS φ, ρN, ρS => ∀ X : Z.S, evalZ2 Z φ ρN (Fin.cons X ρS)

/-- `Z` is a model of full second-order arithmetic `Z₂` (Peano axioms, extensionality,
induction, and full `Π¹_∞`-comprehension with arbitrary parameters). -/
def ModelsZ2 (Z : Z2Struct) : Prop :=
  (∀ x : Z.N, Z.succ x ≠ Z.zero) ∧
  (∀ x y : Z.N, Z.succ x = Z.succ y → x = y) ∧
  (∀ x : Z.N, Z.add x Z.zero = x) ∧
  (∀ x y : Z.N, Z.add x (Z.succ y) = Z.succ (Z.add x y)) ∧
  (∀ x : Z.N, Z.mul x Z.zero = Z.zero) ∧
  (∀ x y : Z.N, Z.mul x (Z.succ y) = Z.add (Z.mul x y) x) ∧
  (∀ X Y : Z.S, (∀ x : Z.N, Z.mem x X ↔ Z.mem x Y) → X = Y) ∧
  (∀ X : Z.S, Z.mem Z.zero X → (∀ x : Z.N, Z.mem x X → Z.mem (Z.succ x) X) →
    ∀ x : Z.N, Z.mem x X) ∧
  (∀ (n k : ℕ) (φ : Z2Formula (n + 1) k) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S),
    ∃ X : Z.S, ∀ x : Z.N, Z.mem x X ↔ evalZ2 Z φ (Fin.cons x ρN) ρS)

/-- Cantor pairing relation `2p = (x + y)(x + y + 1) + 2y` inside a `Z2Struct`. -/
def IsCantorPair (Z : Z2Struct) (x y p : Z.N) : Prop :=
  Z.add p p = Z.add (Z.mul (Z.add x y) (Z.succ (Z.add x y))) (Z.add y y)

/-- `m` belongs to the `i`-th slice of `H` under Cantor pairing. -/
def sliceMem (Z : Z2Struct) (i m : Z.N) (H : Z.S) : Prop :=
  ∃ p : Z.N, IsCantorPair Z i m p ∧ Z.mem p H

/-- The axiom schema `Σ¹_∞-DC₀` of dependent choice in second-order arithmetic. -/
def HasDC (Z : Z2Struct) : Prop :=
  ∀ (n k : ℕ) (φ : Z2Formula (n + 1) (k + 2))
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) (X₀ : Z.S),
    (∀ (i : Z.N) (X : Z.S),
      ∃ Y : Z.S, evalZ2 Z φ (Fin.cons i ρN) (Fin.cons Y (Fin.cons X ρS))) →
    ∃ H : Z.S,
      (∀ m : Z.N, sliceMem Z Z.zero m H ↔ Z.mem m X₀) ∧
      ∀ i : Z.N, ∃ X Y : Z.S,
        (∀ m : Z.N, sliceMem Z i m H ↔ Z.mem m X) ∧
        (∀ m : Z.N, sliceMem Z (Z.succ i) m H ↔ Z.mem m Y) ∧
        evalZ2 Z φ (Fin.cons i ρN) (Fin.cons Y (Fin.cons X ρS))

/-- `Z` is a model of `Z₂ + Σ¹_∞-DC₀`. -/
def ModelsZ2DC (Z : Z2Struct) : Prop :=
  ModelsZ2 Z ∧ HasDC Z

/-- Syntactic data of a uniform first-order parametric interpretation of `Z₂` in `{∈}`. -/
structure ParamInterpZ2InT where
  p : ℕ
  paramCond : MemFormula p
  domN : MemFormula (p + 1)
  eqN : MemFormula (p + 2)
  zeroN : MemFormula (p + 1)
  succN : MemFormula (p + 2)
  addN : MemFormula (p + 3)
  mulN : MemFormula (p + 3)
  domS : MemFormula (p + 1)
  eqS : MemFormula (p + 2)
  memNS : MemFormula (p + 2)

/-- Validity of a parametric interpretation of `Z₂` in `T`. -/
def IsValidZ2Interp (I : ParamInterpZ2InT) : Prop :=
  ∀ (M : Type) [Nonempty M] (R : M → M → Prop), ModelsT R →
    (∃ ρ : Fin I.p → M, evalMem R I.paramCond ρ) ∧
    ∀ ρ : Fin I.p → M, evalMem R I.paramCond ρ →
      ∃ (Z : Z2Struct)
        (qN : {x : M // evalMem R I.domN (Fin.cons x ρ)} → Z.N)
        (qS : {X : M // evalMem R I.domS (Fin.cons X ρ)} → Z.S),
        Function.Surjective qN ∧
        Function.Surjective qS ∧
        (∀ x y, qN x = qN y ↔ evalMem R I.eqN (Fin.cons x.1 (Fin.cons y.1 ρ))) ∧
        (∀ X Y, qS X = qS Y ↔ evalMem R I.eqS (Fin.cons X.1 (Fin.cons Y.1 ρ))) ∧
        (∀ x, qN x = Z.zero ↔ evalMem R I.zeroN (Fin.cons x.1 ρ)) ∧
        (∀ x y, Z.succ (qN x) = qN y ↔
          evalMem R I.succN (Fin.cons x.1 (Fin.cons y.1 ρ))) ∧
        (∀ x y z, Z.add (qN x) (qN y) = qN z ↔
          evalMem R I.addN (Fin.cons x.1 (Fin.cons y.1 (Fin.cons z.1 ρ)))) ∧
        (∀ x y z, Z.mul (qN x) (qN y) = qN z ↔
          evalMem R I.mulN (Fin.cons x.1 (Fin.cons y.1 (Fin.cons z.1 ρ)))) ∧
        (∀ x X, Z.mem (qN x) (qS X) ↔
          evalMem R I.memNS (Fin.cons x.1 (Fin.cons X.1 ρ))) ∧
        ModelsZ2 Z

/-- Syntactic data of a parameter-free interpretation of `{∈}` in `L₂` (over the set sort). -/
structure InterpTInZ2 where
  dom : Z2Formula 0 1
  mem : Z2Formula 0 2

/-- Validity of a parameter-free interpretation of `T` in `Z₂ + Σ¹_∞-DC₀`. -/
def IsValidTInterp (J : InterpTInZ2) : Prop :=
  ∀ (Z : Z2Struct), ModelsZ2DC Z →
    (∃ X : Z.S, evalZ2 Z J.dom Fin.elim0 (Fin.cons X Fin.elim0)) ∧
    ModelsT (M := {X : Z.S // evalZ2 Z J.dom Fin.elim0 (Fin.cons X Fin.elim0)})
      (fun X Y => evalZ2 Z J.mem Fin.elim0 (Fin.cons X.1 (Fin.cons Y.1 Fin.elim0)))

/-- MO 483802: `T` is at least as strong as full second-order arithmetic `Z₂` (there is a uniform
parametric interpretation of `Z₂` in `T`), and `T` is interpretable in `Z₂ + Σ¹_∞-DC₀`. -/
theorem main :
    (∃ I : ParamInterpZ2InT, IsValidZ2Interp I) ∧
    (∃ J : InterpTInZ2, IsValidTInterp J) := by
  sorry

end OMA.S_mo_483802
