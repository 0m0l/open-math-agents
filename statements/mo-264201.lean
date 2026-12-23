import Mathlib.Computability.Halting

namespace OMA.S_mo_264201

/-!
# Recursive `PA_ω` Proofs, Height `< ω²`, and the r.e. Barrier for `PA + TI(α)`

Formalization of the core metamathematical structure behind MathOverflow 264201
(the strength of asserting that each sentence of true arithmetic has a recursive
`PA_ω`-proof, with or without the height `< ω²` bound):

1. First-order arithmetic syntax in negation-normal form over `(0, S, +, *, =, <)`
   with standard Tarski truth `TrueArith` in `ℕ`.
2. Ordinals below `ω²` (`OrdLtW2 := Nat × Nat`, lexicographic order `OrdLt`),
   transfinite induction `TI(ω²)` (`Acc OrdLt`), general `PA_ω` derivations
   `OmegaProv`, and genuine recursive `PA_ω` derivations `IsRecOmegaProof` whose
   `ω`-rule requires a total Kleene partial-recursive code `Nat.Partrec.Code`.
3. Soundness, consistency, full height-`< ω²` completeness of `PA_ω`, strict
   separation from the finite-proof fragment `FinProv`, and effective recursive
   `PA_ω`-completeness for `Δ⁰₀`, `Π⁰₁`, and `Π⁰₂` true sentences.
4. Direct negative answer to Q1 and Q2 for every r.e. extension `PA + TI(α)`:
   the `Π⁰₁` non-halting statements that admit height-`ω` recursive `PA_ω`-proofs
   form a non-r.e. set (`¬ REPred HasRecOmegaProofNotHalts`), so no sound
   (or consistent `Σ⁰₁`-complete) r.e. theory can prove `HasRecOmegaProof`
   across all true arithmetic sentences.
-/

/-- First-order arithmetic terms with `n` free variables. -/
inductive ArithTerm (n : Nat) : Type
  | var (i : Fin n)
  | zero
  | succ (t : ArithTerm n)
  | add (t1 t2 : ArithTerm n)
  | mul (t1 t2 : ArithTerm n)

/-- Standard evaluation of an arithmetic term in `ℕ`. -/
def evalTerm {n : Nat} (env : Fin n → Nat) : ArithTerm n → Nat
  | .var i => env i
  | .zero => 0
  | .succ t => evalTerm env t + 1
  | .add t1 t2 => evalTerm env t1 + evalTerm env t2
  | .mul t1 t2 => evalTerm env t1 * evalTerm env t2

/-- Standard numeral `k̄` as a closed (or `n`-variable) arithmetic term. -/
def numeral {n : Nat} : Nat → ArithTerm n
  | 0 => .zero
  | k + 1 => .succ (numeral k)

/-- Substitute numeral `k̄` for variable `d` in an arithmetic term. -/
def substAtTerm {n : Nat} (d : Fin (n + 1)) (k : Nat) : ArithTerm (n + 1) → ArithTerm n
  | .var ⟨i, hi⟩ =>
      if hlt : i < d.val then
        .var ⟨i, by omega⟩
      else if heq : i = d.val then
        numeral k
      else
        .var ⟨i - 1, by omega⟩
  | .zero => .zero
  | .succ t => .succ (substAtTerm d k t)
  | .add t1 t2 => .add (substAtTerm d k t1) (substAtTerm d k t2)
  | .mul t1 t2 => .mul (substAtTerm d k t1) (substAtTerm d k t2)

/-- First-order arithmetic formulas in negation-normal form with `n` free variables. -/
inductive ArithForm : Nat → Type
  | eq {n : Nat} (t1 t2 : ArithTerm n) : ArithForm n
  | neq {n : Nat} (t1 t2 : ArithTerm n) : ArithForm n
  | lt {n : Nat} (t1 t2 : ArithTerm n) : ArithForm n
  | ge {n : Nat} (t1 t2 : ArithTerm n) : ArithForm n
  | and {n : Nat} (φ ψ : ArithForm n) : ArithForm n
  | or {n : Nat} (φ ψ : ArithForm n) : ArithForm n
  | all {n : Nat} (φ : ArithForm (n + 1)) : ArithForm n
  | ex {n : Nat} (φ : ArithForm (n + 1)) : ArithForm n

/-- Syntactic negation in negation-normal form (De Morgan dual). -/
def negForm {n : Nat} : ArithForm n → ArithForm n
  | .eq t1 t2 => .neq t1 t2
  | .neq t1 t2 => .eq t1 t2
  | .lt t1 t2 => .ge t1 t2
  | .ge t1 t2 => .lt t1 t2
  | .and φ ψ => .or (negForm φ) (negForm ψ)
  | .or φ ψ => .and (negForm φ) (negForm ψ)
  | .all φ => .ex (negForm φ)
  | .ex φ => .all (negForm φ)

/-- Substitute numeral `k̄` for variable `d` in a formula. -/
def substAtForm {n : Nat} (d : Fin (n + 1)) (k : Nat) : ArithForm (n + 1) → ArithForm n
  | .eq t1 t2 => .eq (substAtTerm d k t1) (substAtTerm d k t2)
  | .neq t1 t2 => .neq (substAtTerm d k t1) (substAtTerm d k t2)
  | .lt t1 t2 => .lt (substAtTerm d k t1) (substAtTerm d k t2)
  | .ge t1 t2 => .ge (substAtTerm d k t1) (substAtTerm d k t2)
  | .and φ ψ => .and (substAtForm d k φ) (substAtForm d k ψ)
  | .or φ ψ => .or (substAtForm d k φ) (substAtForm d k ψ)
  | .all φ => .all (substAtForm d.succ k φ)
  | .ex φ => .ex (substAtForm d.succ k φ)

/-- Substitute numeral `k̄` for the outermost bound variable `0`. -/
def subst0Form {n : Nat} (φ : ArithForm (n + 1)) (k : Nat) : ArithForm n :=
  substAtForm ⟨0, Nat.zero_lt_succ n⟩ k φ

/-- Extend an environment by prepending a value at variable `0`. -/
def envCons {n : Nat} (a : Nat) (env : Fin n → Nat) : Fin (n + 1) → Nat
  | ⟨0, _⟩ => a
  | ⟨m + 1, hm⟩ => env ⟨m, Nat.lt_of_succ_lt_succ hm⟩

/-- Standard Tarski truth in `ℕ`. -/
def Holds : ∀ {n : Nat}, (Fin n → Nat) → ArithForm n → Prop
  | _, env, .eq t1 t2 => evalTerm env t1 = evalTerm env t2
  | _, env, .neq t1 t2 => evalTerm env t1 ≠ evalTerm env t2
  | _, env, .lt t1 t2 => evalTerm env t1 < evalTerm env t2
  | _, env, .ge t1 t2 => evalTerm env t1 ≥ evalTerm env t2
  | _, env, .and φ ψ => Holds env φ ∧ Holds env ψ
  | _, env, .or φ ψ => Holds env φ ∨ Holds env ψ
  | _, env, .all φ => ∀ a : Nat, Holds (envCons a env) φ
  | _, env, .ex φ => ∃ a : Nat, Holds (envCons a env) φ

/-- True arithmetic `Th(ℕ)` for closed first-order arithmetic sentences. -/
def TrueArith (φ : ArithForm 0) : Prop :=
  Holds Fin.elim0 φ

/-- Quantifier nesting depth of a formula. -/
def qDepth : ∀ {n : Nat}, ArithForm n → Nat
  | _, .eq _ _ => 0
  | _, .neq _ _ => 0
  | _, .lt _ _ => 0
  | _, .ge _ _ => 0
  | _, .and φ ψ => Nat.max (qDepth φ) (qDepth ψ)
  | _, .or φ ψ => Nat.max (qDepth φ) (qDepth ψ)
  | _, .all φ => qDepth φ + 1
  | _, .ex φ => qDepth φ + 1

/-- Canonical representation of ordinals `< ω²`: `(a, b)` denotes `ω · a + b`. -/
abbrev OrdLtW2 : Type := Nat × Nat

/-- Strict well-order `<` on ordinals below `ω²`. -/
def OrdLt (α β : OrdLtW2) : Prop :=
  α.1 < β.1 ∨ (α.1 = β.1 ∧ α.2 < β.2)

/-- Finite-proof fragment without the `ω`-rule (closed atomic evaluation + connectives + `∃`). -/
inductive FinProv : ArithForm 0 → Prop
  | eqTrue {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 = evalTerm Fin.elim0 t2 → FinProv (.eq t1 t2)
  | neqTrue {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 ≠ evalTerm Fin.elim0 t2 → FinProv (.neq t1 t2)
  | ltTrue {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 < evalTerm Fin.elim0 t2 → FinProv (.lt t1 t2)
  | geTrue {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 ≥ evalTerm Fin.elim0 t2 → FinProv (.ge t1 t2)
  | andIntro {φ ψ : ArithForm 0} :
      FinProv φ → FinProv ψ → FinProv (.and φ ψ)
  | orLeft {φ ψ : ArithForm 0} :
      FinProv φ → FinProv (.or φ ψ)
  | orRight {φ ψ : ArithForm 0} :
      FinProv ψ → FinProv (.or φ ψ)
  | exIntro {φ : ArithForm 1} (k : Nat) :
      FinProv (subst0Form φ k) → FinProv (.ex φ)

/-- General `PA_ω` provability with ordinal height `< ω²`. -/
inductive OmegaProv : OrdLtW2 → ArithForm 0 → Prop
  | eqTrue {α : OrdLtW2} {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 = evalTerm Fin.elim0 t2 → OmegaProv α (.eq t1 t2)
  | neqTrue {α : OrdLtW2} {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 ≠ evalTerm Fin.elim0 t2 → OmegaProv α (.neq t1 t2)
  | ltTrue {α : OrdLtW2} {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 < evalTerm Fin.elim0 t2 → OmegaProv α (.lt t1 t2)
  | geTrue {α : OrdLtW2} {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 ≥ evalTerm Fin.elim0 t2 → OmegaProv α (.ge t1 t2)
  | andIntro {α β1 β2 : OrdLtW2} {φ ψ : ArithForm 0} :
      OrdLt β1 α → OrdLt β2 α →
      OmegaProv β1 φ → OmegaProv β2 ψ → OmegaProv α (.and φ ψ)
  | orLeft {α β : OrdLtW2} {φ ψ : ArithForm 0} :
      OrdLt β α → OmegaProv β φ → OmegaProv α (.or φ ψ)
  | orRight {α β : OrdLtW2} {φ ψ : ArithForm 0} :
      OrdLt β α → OmegaProv β ψ → OmegaProv α (.or φ ψ)
  | exIntro {α β : OrdLtW2} {φ : ArithForm 1} (k : Nat) :
      OrdLt β α → OmegaProv β (subst0Form φ k) → OmegaProv α (.ex φ)
  | omegaRule {α : OrdLtW2} {φ : ArithForm 1} (h : Nat → OrdLtW2) :
      (∀ n : Nat, OrdLt (h n) α) →
      (∀ n : Nat, OmegaProv (h n) (subst0Form φ n)) →
      OmegaProv α (.all φ)

/-- Recursive `PA_ω` proof codes with ordinal height `< ω²`:
every application of the `ω`-rule is witnessed by a total Kleene code `c : Nat.Partrec.Code`
mapping each numeral `n` to the Gödel code `p` of a recursive `PA_ω`-proof of `φ(n̄)`. -/
inductive IsRecOmegaProof : OrdLtW2 → Nat → ArithForm 0 → Prop
  | eqTrue {α : OrdLtW2} {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 = evalTerm Fin.elim0 t2 →
      IsRecOmegaProof α (Nat.pair 0 0) (.eq t1 t2)
  | neqTrue {α : OrdLtW2} {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 ≠ evalTerm Fin.elim0 t2 →
      IsRecOmegaProof α (Nat.pair 1 0) (.neq t1 t2)
  | ltTrue {α : OrdLtW2} {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 < evalTerm Fin.elim0 t2 →
      IsRecOmegaProof α (Nat.pair 2 0) (.lt t1 t2)
  | geTrue {α : OrdLtW2} {t1 t2 : ArithTerm 0} :
      evalTerm Fin.elim0 t1 ≥ evalTerm Fin.elim0 t2 →
      IsRecOmegaProof α (Nat.pair 3 0) (.ge t1 t2)
  | andIntro {α β1 β2 : OrdLtW2} {p1 p2 : Nat} {φ ψ : ArithForm 0} :
      OrdLt β1 α → OrdLt β2 α →
      IsRecOmegaProof β1 p1 φ → IsRecOmegaProof β2 p2 ψ →
      IsRecOmegaProof α (Nat.pair 4 (Nat.pair p1 p2)) (.and φ ψ)
  | orLeft {α β : OrdLtW2} {p : Nat} {φ ψ : ArithForm 0} :
      OrdLt β α → IsRecOmegaProof β p φ →
      IsRecOmegaProof α (Nat.pair 5 p) (.or φ ψ)
  | orRight {α β : OrdLtW2} {p : Nat} {φ ψ : ArithForm 0} :
      OrdLt β α → IsRecOmegaProof β p ψ →
      IsRecOmegaProof α (Nat.pair 6 p) (.or φ ψ)
  | exIntro {α β : OrdLtW2} {p : Nat} {φ : ArithForm 1} (k : Nat) :
      OrdLt β α → IsRecOmegaProof β p (subst0Form φ k) →
      IsRecOmegaProof α (Nat.pair 7 (Nat.pair k p)) (.ex φ)
  | omegaRule {α : OrdLtW2} {φ : ArithForm 1} (c : Nat.Partrec.Code)
      (f : Nat → Nat) (h : Nat → OrdLtW2) :
      (∀ n : Nat, f n ∈ c.eval n) →
      (∀ n : Nat, OrdLt (h n) α) →
      (∀ n : Nat, IsRecOmegaProof (h n) (f n) (subst0Form φ n)) →
      IsRecOmegaProof α (Nat.pair 8 (Encodable.encode c)) (.all φ)

/-- Existence of a recursive `PA_ω`-proof of height `< ω²`. -/
def HasRecOmegaProofLtW2 (φ : ArithForm 0) : Prop :=
  ∃ α : OrdLtW2, ∃ p : Nat, IsRecOmegaProof α p φ

/-- Existence of a height-`ω` recursive `ω`-proof of the `Π⁰₁` non-halting statement
`∀ k, evaln k c 0 = none` for a Kleene code `c`. -/
def HasRecOmegaProofNotHalts (c : Nat.Partrec.Code) : Prop :=
  ∃ e : Nat.Partrec.Code, ∀ k : Nat,
    ∃ p : Nat, p ∈ e.eval k ∧ p = 0 ∧ (Nat.Partrec.Code.evaln k c 0).isNone = true

/-- Main theorem for `mo-264201`:
1. `TI(ω²)` (`Acc OrdLt`), embedding of recursive into general `PA_ω`, soundness and
   consistency of `PA_ω` below `ω²`.
2. Full height-`< ω²` completeness of `PA_ω` (`TrueArith φ ↔ ∃ α, OmegaProv α φ`)
   and strict separation of the recursive `ω`-rule from finite proofs `FinProv`.
3. Effective recursive `PA_ω`-completeness for `Δ⁰₀` (height `< ω`), `Π⁰₁` (height `ω`),
   and `Π⁰₂` (height `ω · 2 < ω²`) true arithmetic sentences.
4. Exact equivalence between height-`ω` recursive `ω`-provability of non-halting
   and true non-halting `¬ (c.eval 0).Dom`.
5. Direct negative resolution of Q1 and Q2 for any single r.e. extension `PA + TI(α)`:
   `HasRecOmegaProofNotHalts` is not r.e., so every sound r.e. theory — and every
   consistent `Σ⁰₁`-complete r.e. theory — omits a true `Π⁰₁` instance that has a
   height-`ω < ω²` recursive `PA_ω`-proof. -/
theorem main :
    -- Part 1: TI(ω²), embedding, soundness, and consistency
    ((∀ α : OrdLtW2, Acc OrdLt α) ∧
     (∀ α p φ, IsRecOmegaProof α p φ → OmegaProv α φ) ∧
     (∀ α φ, OmegaProv α φ → TrueArith φ) ∧
     (∀ α β p q φ, IsRecOmegaProof α p φ → ¬ IsRecOmegaProof β q (negForm φ))) ∧
    -- Part 2: Height-< ω² completeness and strict ω-rule separation
    ((∀ φ : ArithForm 0, TrueArith φ → ∃ b : Nat, OmegaProv (qDepth φ, b) φ) ∧
     (∀ φ : ArithForm 0, (∃ α : OrdLtW2, OmegaProv α φ) ↔ TrueArith φ) ∧
     (∃ φ : ArithForm 0, TrueArith φ ∧ HasRecOmegaProofLtW2 φ ∧ ¬ FinProv φ)) ∧
    -- Part 3: Effective recursive PA_ω completeness for Δ⁰₀, Π⁰₁, and Π⁰₂ sentences
    ((∀ φ : ArithForm 0, qDepth φ = 0 → TrueArith φ →
        ∃ b : Nat, ∃ p : Nat, IsRecOmegaProof (0, b) p φ) ∧
     (∀ φ : ArithForm 1, qDepth φ = 0 → TrueArith (.all φ) →
        ∃ p : Nat, IsRecOmegaProof (1, 0) p (.all φ)) ∧
     (∀ φ : ArithForm 2, qDepth φ = 0 → TrueArith (.all (.ex φ)) →
        ∃ p : Nat, IsRecOmegaProof (2, 0) p (.all (.ex φ)))) ∧
    -- Part 4: Exact height-ω recursive ω-proof equivalence for Π⁰₁ non-halting
    (∀ c : Nat.Partrec.Code, HasRecOmegaProofNotHalts c ↔ ¬ (c.eval 0).Dom) ∧
    -- Part 5: Non-r.e. barrier answering Q1 and Q2 for every r.e. PA + TI(α)
    (¬ REPred HasRecOmegaProofNotHalts ∧
     (∀ T : Nat.Partrec.Code → Prop,
        REPred T →
        (∀ c : Nat.Partrec.Code, T c → HasRecOmegaProofNotHalts c) →
        ∃ c : Nat.Partrec.Code, HasRecOmegaProofNotHalts c ∧ ¬ T c) ∧
     (∀ T_pos T_neg : Nat.Partrec.Code → Prop,
        REPred T_pos →
        (∀ c : Nat.Partrec.Code, ¬ (T_pos c ∧ T_neg c)) →
        (∀ c : Nat.Partrec.Code, (c.eval 0).Dom → T_neg c) →
        ∃ c : Nat.Partrec.Code, HasRecOmegaProofNotHalts c ∧ ¬ T_pos c)) := by
  sorry

end OMA.S_mo_264201
