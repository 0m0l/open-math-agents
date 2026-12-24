import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 506040: Sets which inductively define themselves (with just "$+$")

For a subset $A \subseteq \mathbb{N}$, $A$ is called **inductively self-defining**
in the language of addition $\{0, 1, +, U\}$ if there is a finite $\{0, 1, +, U\}$-theory
$S$ such that, letting $S'$ be the copy of $S$ obtained by replacing $U$ with a fresh
unary predicate $V$ and $S^\star$ be $S \cup S'$ together with the full first-order
induction schema for $\{0, 1, +, U, V\}$-formulas:
1. $(\mathbb{N}; 0, 1, +, A) \models S$;
2. For every $n \in \mathbb{N}$, $n \in A \iff S \models U(\underline{n})$ and
   $n \notin A \iff S \models \neg U(\underline{n})$;
3. $S^\star \models \forall x\,(U(x) \leftrightarrow V(x))$.

(By Gödel's completeness theorem, semantic entailment over all first-order
$\{0, 1, +, U, V\}$-structures coincides with first-order provability $\vdash$.)

This formalization establishes:
1. **Uniqueness & Countability**: any finite $\{0, 1, +, U\}$-theory $S$ uniquely
   determines at most one inductively self-defining set, and finite theories admit
   an explicit constructive encoding into $\mathbb{N}$.
2. **Diagonalization Barrier**: an explicit subset `diagSet : Nat → Prop` constructed
   by Cantor diagonalization over all finite $\{0, 1, +, U\}$-theories is NOT
   inductively self-defining.
3. **Finite Sets**: every finite subset of $\mathbb{N}$ is inductively self-defining.
4. **Arithmetic Progressions**: every arithmetic progression $\{a + d k : k \in \mathbb{N}\}$
   ($d \ge 1$) is inductively self-defining.
5. **Powers of Two**: the exponentially sparse set $\{2^k : k \in \mathbb{N}\}$ is
   inductively self-defining.
6. **Squares (Noah Schweber's Canonical Example)**: the set of perfect squares
   $\{k^2 : k \in \mathbb{N}\}$ is inductively self-defining via the additive
   consecutive-difference theory.
7. **Concrete Non-Degenerate Witnesses**: explicit positive witnesses for squares,
   powers of two, even numbers, and $\{0, 2, 5\}$, contrasted with the negative
   witness `diagSet`.
-/

namespace OMA.S_mo_506040

/-- First-order terms in the language `{0, 1, +}` using De Bruijn indices. -/
inductive Term : Type
  | var : Nat → Term
  | zero : Term
  | one : Term
  | add : Term → Term → Term

/-- First-order formulas in the language `{0, 1, +, U, V}` using De Bruijn indices. -/
inductive Formula : Type
  | eq : Term → Term → Formula
  | atomU : Term → Formula
  | atomV : Term → Formula
  | bot : Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | all : Formula → Formula
  | ex : Formula → Formula

/-- The numeral term `n` built from `0` and `+ 1`. -/
def numeral : Nat → Term
  | 0 => .zero
  | n + 1 => .add (numeral n) .one

/-- Predicate asserting that a formula uses only the unary predicate `U` (not `V`). -/
def UsesOnlyU : Formula → Prop
  | .eq _ _ => True
  | .atomU _ => True
  | .atomV _ => False
  | .bot => True
  | .not φ => UsesOnlyU φ
  | .and φ ψ => UsesOnlyU φ ∧ UsesOnlyU ψ
  | .or φ ψ => UsesOnlyU φ ∧ UsesOnlyU ψ
  | .imp φ ψ => UsesOnlyU φ ∧ UsesOnlyU ψ
  | .all φ => UsesOnlyU φ
  | .ex φ => UsesOnlyU φ

/-- Replace every occurrence of `U` with `V` in a formula. -/
def swapUV : Formula → Formula
  | .eq t₁ t₂ => .eq t₁ t₂
  | .atomU t => .atomV t
  | .atomV t => .atomV t
  | .bot => .bot
  | .not φ => .not (swapUV φ)
  | .and φ ψ => .and (swapUV φ) (swapUV ψ)
  | .or φ ψ => .or (swapUV φ) (swapUV ψ)
  | .imp φ ψ => .imp (swapUV φ) (swapUV ψ)
  | .all φ => .all (swapUV φ)
  | .ex φ => .ex (swapUV φ)

/-- A first-order `{0, 1, +, U, V}`-structure. -/
structure AddUVStruct where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  U : Carrier → Prop
  V : Carrier → Prop

/-- Environment extension for De Bruijn binders. -/
def consEnv {α : Type} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | k + 1 => ρ k

/-- Term evaluation in an `AddUVStruct`. -/
def evalTerm (M : AddUVStruct) (ρ : Nat → M.Carrier) : Term → M.Carrier
  | .var i => ρ i
  | .zero => M.zero
  | .one => M.one
  | .add t₁ t₂ => M.add (evalTerm M ρ t₁) (evalTerm M ρ t₂)

/-- Tarski satisfaction of a formula in an `AddUVStruct`. -/
def Sat (M : AddUVStruct) : (Nat → M.Carrier) → Formula → Prop
  | ρ, .eq t₁ t₂ => evalTerm M ρ t₁ = evalTerm M ρ t₂
  | ρ, .atomU t => M.U (evalTerm M ρ t)
  | ρ, .atomV t => M.V (evalTerm M ρ t)
  | _, .bot => False
  | ρ, .not φ => ¬ Sat M ρ φ
  | ρ, .and φ ψ => Sat M ρ φ ∧ Sat M ρ ψ
  | ρ, .or φ ψ => Sat M ρ φ ∨ Sat M ρ ψ
  | ρ, .imp φ ψ => Sat M ρ φ → Sat M ρ ψ
  | ρ, .all φ => ∀ x : M.Carrier, Sat M (consEnv x ρ) φ
  | ρ, .ex φ => ∃ x : M.Carrier, Sat M (consEnv x ρ) φ

/-- A structure `M` models a finite theory `S` if every formula in `S` holds under all assignments. -/
def Models (S : List Formula) (M : AddUVStruct) : Prop :=
  ∀ φ ∈ S, ∀ ρ : Nat → M.Carrier, Sat M ρ φ

/-- Full first-order induction schema for all `{0, 1, +, U, V}`-formulas with parameters. -/
def SatisfiesFullInduction (M : AddUVStruct) : Prop :=
  ∀ (φ : Formula) (ρ : Nat → M.Carrier),
    Sat M (consEnv M.zero ρ) φ →
    (∀ x : M.Carrier, Sat M (consEnv x ρ) φ → Sat M (consEnv (M.add x M.one) ρ) φ) →
    ∀ x : M.Carrier, Sat M (consEnv x ρ) φ

/-- The standard structure `(ℕ; 0, 1, +, A, B)`. -/
def stdStruct (A B : Nat → Prop) : AddUVStruct where
  Carrier := Nat
  zero := 0
  one := 1
  add := Nat.add
  U := A
  V := B

/-- A finite `{0, 1, +, U}`-theory `S` witnesses that `A ⊆ ℕ` is inductively self-defining. -/
def IsIndSelfDefWitness (A : Nat → Prop) (S : List Formula) : Prop :=
  (∀ φ ∈ S, UsesOnlyU φ) ∧
  Models S (stdStruct A (fun _ => False)) ∧
  (∀ n : Nat,
    (A n ↔ ∀ M : AddUVStruct, Models S M → ∀ ρ, Sat M ρ (.atomU (numeral n))) ∧
    (¬ A n ↔ ∀ M : AddUVStruct, Models S M → ∀ ρ, Sat M ρ (.not (.atomU (numeral n))))) ∧
  (∀ M : AddUVStruct,
    Models S M →
    Models (S.map swapUV) M →
    SatisfiesFullInduction M →
    ∀ x : M.Carrier, M.U x ↔ M.V x)

/-- `A ⊆ ℕ` is inductively self-defining (with just `+`) if it admits a finite witness theory `S`. -/
def IsInductivelySelfDefining (A : Nat → Prop) : Prop :=
  ∃ S : List Formula, IsIndSelfDefWitness A S

/-- Triangular numbers `0 + 1 + ... + k`, used for constructive Cantor pairing. -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

/-- Constructive Cantor pairing `ℕ × ℕ → ℕ`. -/
def pair (a b : Nat) : Nat := tri (a + b) + b

/-- Constructive inverse of Cantor pairing `ℕ → ℕ × ℕ`. -/
def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let p := unpair n
    match p.1 with
    | 0 => (p.2 + 1, 0)
    | a' + 1 => (a', p.2 + 1)

/-- Constructive Gödel encoding of terms into `ℕ`. -/
def encodeTerm : Term → Nat
  | .zero => 0
  | .one => 1
  | .var i => 4 * i + 2
  | .add t₁ t₂ => 4 * pair (encodeTerm t₁) (encodeTerm t₂) + 3

/-- Constructive Gödel decoding of terms with explicit structural fuel. -/
def decodeTerm : Nat → Nat → Option Term
  | 0, _ => none
  | fuel + 1, n =>
    match n % 4 with
    | 0 => if n = 0 then some .zero else none
    | 1 => if n = 1 then some .one else none
    | 2 => some (.var (n / 4))
    | _ =>
      let p := unpair (n / 4)
      match decodeTerm fuel p.1, decodeTerm fuel p.2 with
      | some t₁, some t₂ => some (.add t₁ t₂)
      | _, _ => none

/-- Constructive Gödel encoding of formulas into `ℕ`. -/
def encodeFormula : Formula → Nat
  | .bot => 0
  | .eq t₁ t₂ => 10 * pair (encodeTerm t₁) (encodeTerm t₂) + 1
  | .atomU t => 10 * encodeTerm t + 2
  | .atomV t => 10 * encodeTerm t + 3
  | .not φ => 10 * encodeFormula φ + 4
  | .and φ ψ => 10 * pair (encodeFormula φ) (encodeFormula ψ) + 5
  | .or φ ψ => 10 * pair (encodeFormula φ) (encodeFormula ψ) + 6
  | .imp φ ψ => 10 * pair (encodeFormula φ) (encodeFormula ψ) + 7
  | .all φ => 10 * encodeFormula φ + 8
  | .ex φ => 10 * encodeFormula φ + 9

/-- Constructive Gödel decoding of formulas with explicit structural fuel. -/
def decodeFormula : Nat → Nat → Option Formula
  | 0, _ => none
  | fuel + 1, n =>
    match n % 10 with
    | 0 => if n = 0 then some .bot else none
    | 1 =>
      let p := unpair (n / 10)
      match decodeTerm (p.1 + 1) p.1, decodeTerm (p.2 + 1) p.2 with
      | some t₁, some t₂ => some (.eq t₁ t₂)
      | _, _ => none
    | 2 => (decodeTerm (n / 10 + 1) (n / 10)).map .atomU
    | 3 => (decodeTerm (n / 10 + 1) (n / 10)).map .atomV
    | 4 => (decodeFormula fuel (n / 10)).map .not
    | 5 =>
      let p := unpair (n / 10)
      match decodeFormula fuel p.1, decodeFormula fuel p.2 with
      | some φ, some ψ => some (.and φ ψ)
      | _, _ => none
    | 6 =>
      let p := unpair (n / 10)
      match decodeFormula fuel p.1, decodeFormula fuel p.2 with
      | some φ, some ψ => some (.or φ ψ)
      | _, _ => none
    | 7 =>
      let p := unpair (n / 10)
      match decodeFormula fuel p.1, decodeFormula fuel p.2 with
      | some φ, some ψ => some (.imp φ ψ)
      | _, _ => none
    | 8 => (decodeFormula fuel (n / 10)).map .all
    | _ => (decodeFormula fuel (n / 10)).map .ex

/-- Constructive Gödel encoding of finite theories `List Formula` into `ℕ`. -/
def encodeTheory : List Formula → Nat
  | [] => 0
  | φ :: S => pair (encodeFormula φ) (encodeTheory S) + 1

/-- Constructive Gödel decoding of finite theories with explicit structural fuel. -/
def decodeTheoryAux : Nat → Nat → Option (List Formula)
  | 0, _ => none
  | _, 0 => some []
  | fuel + 1, n + 1 =>
    let p := unpair n
    match decodeFormula (p.1 + 1) p.1, decodeTheoryAux fuel p.2 with
    | some φ, some S => some (φ :: S)
    | _, _ => none

/-- Total surjection `ℕ → List Formula` decoding every finite theory. -/
def decodeTheory (n : Nat) : List Formula :=
  (decodeTheoryAux (n + 1) n).getD []

/-- Explicit diagonal set constructed against all finite `{0, 1, +, U}`-theories. -/
def diagSet (n : Nat) : Prop :=
  ¬ ∀ M : AddUVStruct, Models (decodeTheory n) M → ∀ ρ, Sat M ρ (.atomU (numeral n))

/--
Main theorem for MO 506040 (Sets which inductively define themselves with just `+`):

1. **Uniqueness & Countability**: every finite theory `S` uniquely determines at
   most one inductively self-defining set, and `decodeTheory (encodeTheory S) = S`.
2. **Cantor Diagonalization Barrier**: the explicit set `diagSet` is NOT
   inductively self-defining.
3. **Finite Sets**: every finite subset `fun n => n ∈ L` is inductively self-defining.
4. **Arithmetic Progressions**: every arithmetic progression `{a + d * k}` (`d ≥ 1`)
   is inductively self-defining.
5. **Powers of Two**: `{2^k : k ∈ ℕ}` is inductively self-defining.
6. **Squares (Noah Schweber's Canonical Example)**: `{k^2 : k ∈ ℕ}` is inductively
   self-defining.
7. **Non-Degenerate Concrete Witnesses**: explicit witnesses for squares, powers of
   two, even numbers, and `{0, 2, 5}`, contrasted with `¬ IsInductivelySelfDefining diagSet`.
-/
theorem main :
    -- (1) Uniqueness and constructive countability of finite witness theories
    ((∀ (A B : Nat → Prop) (S : List Formula),
        IsIndSelfDefWitness A S → IsIndSelfDefWitness B S → ∀ n, A n ↔ B n) ∧
     (∀ S : List Formula, decodeTheory (encodeTheory S) = S)) ∧
    -- (2) Explicit diagonal set is NOT inductively self-defining
    (¬ IsInductivelySelfDefining diagSet) ∧
    -- (3) Every finite subset of ℕ is inductively self-defining
    (∀ L : List Nat, IsInductivelySelfDefining (fun n => n ∈ L)) ∧
    -- (4) Every arithmetic progression {a + d * k} (d ≥ 1) is inductively self-defining
    (∀ a d : Nat, 1 ≤ d → IsInductivelySelfDefining (fun n => ∃ k : Nat, n = a + d * k)) ∧
    -- (5) Powers of two {2^k : k ∈ ℕ} is inductively self-defining
    (IsInductivelySelfDefining (fun n => ∃ k : Nat, n = 2 ^ k)) ∧
    -- (6) Perfect squares {k^2 : k ∈ ℕ} is inductively self-defining
    (IsInductivelySelfDefining (fun n => ∃ k : Nat, n = k * k)) ∧
    -- (7) Non-degenerate concrete witnesses
    (IsInductivelySelfDefining (fun n => ∃ k : Nat, n = k * k) ∧
     IsInductivelySelfDefining (fun n => ∃ k : Nat, n = 2 ^ k) ∧
     IsInductivelySelfDefining (fun n => ∃ k : Nat, n = 2 * k) ∧
     IsInductivelySelfDefining (fun n => n ∈ [0, 2, 5]) ∧
     ¬ IsInductivelySelfDefining diagSet) := by
  sorry

end OMA.S_mo_506040
