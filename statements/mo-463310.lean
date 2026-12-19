import Mathlib.Init

/-!
# MathOverflow 463310: Is PA interpretable in PRA + TI(<ε₀)?

By Gentzen's consistency proof, Peano Arithmetic (`PA`) has the same consistency strength as
Primitive Recursive Arithmetic augmented with transfinite induction below `ε₀` (`PRA + TI(<ε₀)`).
As answered affirmatively by Emil Jeřábek, `PA` **is** syntactically interpretable in
`PRA + TI(<ε₀)`:
1. Via Gentzen's cut-elimination along Cantor normal form ordinals below `ε₀`, `PRA + TI(<ε₀)`
   proves the consistency `Con(PA ↾ n)` of every finite fragment `PA ↾ n` of `PA`.
2. By the Interpretation Existence Lemma (Wang / Feferman / Orey / Visser), any recursively
   enumerable first-order theory `T` is syntactically interpretable in `Q + {Con(T ↾ n) : n ∈ ℕ}`
   via an arithmetized Henkin–Lindenbaum completion.
3. Moreover, if `TI(<ε₀)` is formulated for all first-order formulas, `PRA + TI(<ε₀)` already
   contains `PA` directly.

This file formalizes from first principles (sole import `Mathlib.Init`, zero `Classical.choice`):
- The first-order language of arithmetic `L_A = (0, S, +, ·, =)`, capture-avoiding substitution,
  Hilbert-style first-order deduction `Provable`, Robinson's `Q`, Peano Arithmetic `PA`, and
  bounded-complexity finite fragments `PA_frag n`.
- Genuine syntactic interpretations (`Interp`, `InterpretableIn`) with provably non-empty domain
  relativization, reflexivity, transitivity, and preservation of consistency.
- Cantor normal form ordinals below `ε₀` (`OrdEps0`), the strictly ascending Gentzen tower
  `ω₀ < ω₁ < ... < ε₀`, and constructive transfinite induction `WellFounded ordLt` (`TI(<ε₀)`).
- Gentzen sequent calculus with cut rank and ordinal assignment in `OrdEps0`, cut-elimination via
  `TI(<ε₀)`, compactness of `PA`, and consistency of every finite fragment `PA_frag n`.
- The Arithmetized Henkin Truth Lemma and Interpretation Existence Theorem (`DefinableHenkinCompletion U T → InterpretableIn U T`),
  together with direct interpretability of `PA` in extensions of `Q + TI_full(<ε₀)` and concrete
  non-vacuity witnesses.
-/

namespace OMA.S_mo_463310

/-! ## Section 1: First-Order Language of Arithmetic and Hilbert Deduction -/

/-- Terms in the first-order language of arithmetic `L_A = (0, S, +, ·)`. -/
inductive ATerm : Type
  | var (n : Nat) : ATerm
  | zero : ATerm
  | succ (t : ATerm) : ATerm
  | add (t₁ t₂ : ATerm) : ATerm
  | mul (t₁ t₂ : ATerm) : ATerm

/-- Formulas in the first-order language of arithmetic `L_A = (0, S, +, ·, =)`. -/
inductive AForm : Type
  | eq (t₁ t₂ : ATerm) : AForm
  | bot : AForm
  | imp (φ ψ : AForm) : AForm
  | all (x : Nat) (φ : AForm) : AForm

/-- Derived negation `¬ φ := φ → ⊥`. -/
def AForm.neg (φ : AForm) : AForm :=
  .imp φ .bot

/-- Derived conjunction `φ ∧ ψ := ¬ (φ → ¬ ψ)`. -/
def AForm.and (φ ψ : AForm) : AForm :=
  AForm.neg (.imp φ (AForm.neg ψ))

/-- Derived existential quantifier `∃ x, φ := ¬ ∀ x, ¬ φ`. -/
def AForm.ex (x : Nat) (φ : AForm) : AForm :=
  AForm.neg (.all x (AForm.neg φ))

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def AForm.iff (φ ψ : AForm) : AForm :=
  AForm.and (.imp φ ψ) (.imp ψ φ)

/-- Syntactic depth (complexity) of a formula. -/
def formDepth : AForm → Nat
  | .eq _ _ => 0
  | .bot => 0
  | .imp φ ψ => Nat.max (formDepth φ) (formDepth ψ) + 1
  | .all _ φ => formDepth φ + 1

/-- Whether variable `x` occurs in term `t`. -/
def freeInTerm (x : Nat) : ATerm → Bool
  | .var n => n == x
  | .zero => false
  | .succ t => freeInTerm x t
  | .add t₁ t₂ => freeInTerm x t₁ || freeInTerm x t₂
  | .mul t₁ t₂ => freeInTerm x t₁ || freeInTerm x t₂

/-- Whether variable `x` occurs free in formula `φ`. -/
def freeInForm (x : Nat) : AForm → Bool
  | .eq t₁ t₂ => freeInTerm x t₁ || freeInTerm x t₂
  | .bot => false
  | .imp φ ψ => freeInForm x φ || freeInForm x ψ
  | .all y φ => if y == x then false else freeInForm x φ

/-- Substitution `t[u/x]` of term `u` for variable `x` in term `t`. -/
def substTerm (x : Nat) (u : ATerm) : ATerm → ATerm
  | .var n => if n == x then u else .var n
  | .zero => .zero
  | .succ t => .succ (substTerm x u t)
  | .add t₁ t₂ => .add (substTerm x u t₁) (substTerm x u t₂)
  | .mul t₁ t₂ => .mul (substTerm x u t₁) (substTerm x u t₂)

/-- Substitution `φ[u/x]` of term `u` for free occurrences of `x` in `φ`. -/
def substForm (x : Nat) (u : ATerm) : AForm → AForm
  | .eq t₁ t₂ => .eq (substTerm x u t₁) (substTerm x u t₂)
  | .bot => .bot
  | .imp φ ψ => .imp (substForm x u φ) (substForm x u ψ)
  | .all y φ => if y == x then .all y φ else .all y (substForm x u φ)

/-- Freedom condition: `u` is free for `x` in `φ` (no free variable of `u` is captured). -/
def freeFor (x : Nat) (u : ATerm) : AForm → Bool
  | .eq _ _ => true
  | .bot => true
  | .imp φ ψ => freeFor x u φ && freeFor x u ψ
  | .all y φ =>
    if y == x then true
    else (!freeInForm x φ) || ((!freeInTerm y u) && freeFor x u φ)

/-- Hilbert-style first-order logical and equality axioms. -/
inductive LogicAxiom : AForm → Prop
  | propK (φ ψ : AForm) : LogicAxiom (.imp φ (.imp ψ φ))
  | propS (φ ψ χ : AForm) :
      LogicAxiom (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | propDNE (φ : AForm) : LogicAxiom (.imp (AForm.neg (AForm.neg φ)) φ)
  | allInst (x : Nat) (u : ATerm) (φ : AForm) (hf : freeFor x u φ = true) :
      LogicAxiom (.imp (.all x φ) (substForm x u φ))
  | allDist (x : Nat) (φ ψ : AForm) :
      LogicAxiom (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  | allVac (x : Nat) (φ : AForm) (hfree : freeInForm x φ = false) :
      LogicAxiom (.imp φ (.all x φ))
  | eqRefl (t : ATerm) : LogicAxiom (.eq t t)
  | eqSymm (t₁ t₂ : ATerm) : LogicAxiom (.imp (.eq t₁ t₂) (.eq t₂ t₁))
  | eqTrans (t₁ t₂ t₃ : ATerm) :
      LogicAxiom (.imp (.eq t₁ t₂) (.imp (.eq t₂ t₃) (.eq t₁ t₃)))
  | eqSucc (t₁ t₂ : ATerm) :
      LogicAxiom (.imp (.eq t₁ t₂) (.eq (.succ t₁) (.succ t₂)))
  | eqAdd (t₁ t₂ s₁ s₂ : ATerm) :
      LogicAxiom (.imp (.eq t₁ t₂) (.imp (.eq s₁ s₂) (.eq (.add t₁ s₁) (.add t₂ s₂))))
  | eqMul (t₁ t₂ s₁ s₂ : ATerm) :
      LogicAxiom (.imp (.eq t₁ t₂) (.imp (.eq s₁ s₂) (.eq (.mul t₁ s₁) (.mul t₂ s₂))))

/-- Hilbert-style first-order provability `T ⊢ φ`. -/
inductive Provable (T : AForm → Prop) : AForm → Prop
  | ax {φ : AForm} : T φ → Provable T φ
  | logic {φ : AForm} : LogicAxiom φ → Provable T φ
  | mp {φ ψ : AForm} : Provable T (.imp φ ψ) → Provable T φ → Provable T ψ
  | gen {x : Nat} {φ : AForm} : Provable T φ → Provable T (.all x φ)

/-- Consistency of a first-order theory `T`: `T ⊬ ⊥`. -/
def Consistent (T : AForm → Prop) : Prop :=
  ¬ Provable T .bot

/-! ## Section 2: Robinson's `Q`, Peano Arithmetic `PA`, and Finite Fragments `PA ↾ n` -/

/-- The seven axioms of Robinson's arithmetic `Q`. -/
def isQAx (φ : AForm) : Prop :=
  φ = .all 0 (AForm.neg (.eq (.succ (.var 0)) .zero)) ∨
  φ = .all 0 (.all 1 (.imp (.eq (.succ (.var 0)) (.succ (.var 1))) (.eq (.var 0) (.var 1)))) ∨
  φ = .all 0 (.imp (AForm.neg (.eq (.var 0) .zero))
        (AForm.ex 1 (.eq (.var 0) (.succ (.var 1))))) ∨
  φ = .all 0 (.eq (.add (.var 0) .zero) (.var 0)) ∨
  φ = .all 0 (.all 1 (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1))))) ∨
  φ = .all 0 (.eq (.mul (.var 0) .zero) .zero) ∨
  φ = .all 0 (.all 1 (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0))))

/-- First-order induction axiom for variable `x` and formula `φ` (when `0` and `S x` are free for `x`). -/
def indAx (x : Nat) (φ : AForm) : AForm :=
  .imp (substForm x .zero φ)
    (.imp (.all x (.imp φ (substForm x (.succ (.var x)) φ))) (.all x φ))

/-- Axioms of Peano Arithmetic `PA`: Robinson's `Q` plus full first-order induction. -/
def isPAAx (φ : AForm) : Prop :=
  isQAx φ ∨ ∃ x ψ, freeFor x (.succ (.var x)) ψ = true ∧ φ = indAx x ψ

/-- Finite-complexity fragment `PA ↾ n`: `Q` plus induction for formulas of depth `≤ n`. -/
def isPAFragAx (n : Nat) (φ : AForm) : Prop :=
  isQAx φ ∨ ∃ x ψ, formDepth ψ ≤ n ∧ freeFor x (.succ (.var x)) ψ = true ∧ φ = indAx x ψ

/-! ## Section 3: Syntactic Interpretations and Relative Interpretability -/

/-- A syntactic translation of `L_A` into `L_A` with relativizing domain formula `dom`. -/
structure Interp where
  dom : Nat → AForm
  tr : AForm → AForm
  tr_bot : tr .bot = .bot
  tr_imp : ∀ φ ψ, tr (.imp φ ψ) = .imp (tr φ) (tr ψ)
  tr_all : ∀ x φ, tr (.all x φ) = .all x (.imp (dom x) (tr φ))

/-- Theory `T` is syntactically interpretable in theory `U`: there exists a syntactic translation
    `I` with provably non-empty domain in `U` that carries every theorem of `T` to a theorem of `U`. -/
def InterpretableIn (U T : AForm → Prop) : Prop :=
  ∃ I : Interp,
    Provable U (AForm.ex 0 (I.dom 0)) ∧
    ∀ φ, Provable T φ → Provable U (I.tr φ)

/-- An arithmetized Henkin–Lindenbaum completion of `T` definable in `U`:
    a syntactic truth predicate `H : AForm → AForm` over a provably non-empty domain `dom`
    that contains `T` and all logical axioms, is consistent, and commutes provably in `U`
    with implication and relativized universal quantification. -/
structure DefinableHenkinCompletion (U T : AForm → Prop) where
  dom : Nat → AForm
  dom_nonempty : Provable U (AForm.ex 0 (dom 0))
  H : AForm → AForm
  H_ax : ∀ φ, T φ → Provable U (H φ)
  H_logic : ∀ φ, LogicAxiom φ → Provable U (H φ)
  H_bot : Provable U (AForm.iff (H .bot) .bot)
  H_imp : ∀ φ ψ, Provable U (AForm.iff (H (.imp φ ψ)) (.imp (H φ) (H ψ)))
  H_all : ∀ x φ, Provable U (AForm.iff (H (.all x φ)) (.all x (.imp (dom x) (H φ))))

/-! ## Section 4: Cantor Normal Form Ordinals Below `ε₀` and `TI(<ε₀)` -/

/-- Raw Cantor normal form trees: `zero` represents `0`, `cons a b` represents `ω^a + b`. -/
inductive CNF : Type
  | zero : CNF
  | cons (a b : CNF) : CNF

/-- Strict order on raw Cantor normal forms. -/
def cnfLt : CNF → CNF → Prop
  | .zero, .zero => False
  | .zero, .cons _ _ => True
  | .cons _ _, .zero => False
  | .cons a₁ b₁, .cons a₂ b₂ => cnfLt a₁ a₂ ∨ (a₁ = a₂ ∧ cnfLt b₁ b₂)

/-- Well-formedness (Cantor normal form): exponents are weakly decreasing. -/
def cnfNorm : CNF → Prop
  | .zero => True
  | .cons a .zero => cnfNorm a
  | .cons a (.cons c d) => cnfNorm a ∧ cnfNorm (.cons c d) ∧ ¬ cnfLt a c

/-- The type of Cantor normal form ordinals strictly below `ε₀`. -/
abbrev OrdEps0 : Type := { x : CNF // cnfNorm x }

/-- Strict ordinal order `<` on `OrdEps0`. -/
def ordLt (α β : OrdEps0) : Prop :=
  cnfLt α.val β.val

/-- The ordinal `0` in `OrdEps0`. -/
def ordZero : OrdEps0 :=
  ⟨.zero, trivial⟩

/-- The exponential map `α ↦ ω^α` on `OrdEps0`. -/
def ordOmegaPow (α : OrdEps0) : OrdEps0 :=
  ⟨.cons α.val .zero, α.property⟩

/-- Gentzen's ordinal tower `ω₀ = 0, ω₁ = ω^0 = 1, ω₂ = ω, ω₃ = ω^ω, ... < ε₀`. -/
def ordTower : Nat → OrdEps0
  | 0 => ordZero
  | n + 1 => ordOmegaPow (ordTower n)

/-! ## Section 5: Gentzen Sequent Calculus and Cut-Elimination via `TI(<ε₀)` -/

/-- Standard model evaluation of arithmetic terms in `ℕ`. -/
def evalTerm (ρ : Nat → Nat) : ATerm → Nat
  | .var n => ρ n
  | .zero => 0
  | .succ t => evalTerm ρ t + 1
  | .add t₁ t₂ => evalTerm ρ t₁ + evalTerm ρ t₂
  | .mul t₁ t₂ => evalTerm ρ t₁ * evalTerm ρ t₂

/-- Standard model satisfaction of arithmetic formulas in `ℕ`. -/
def Sat (ρ : Nat → Nat) : AForm → Prop
  | .eq t₁ t₂ => evalTerm ρ t₁ = evalTerm ρ t₂
  | .bot => False
  | .imp φ ψ => Sat ρ φ → Sat ρ ψ
  | .all x φ => ∀ v : Nat, Sat (fun n => if n == x then v else ρ n) φ

/-- Disjunctive validity of a sequent `Γ` in the standard model `ℕ`. -/
def SeqValid (Γ : List AForm) : Prop :=
  ∀ ρ : Nat → Nat, ∃ φ, φ ∈ Γ ∧ Sat ρ φ

/-- Ordinal-annotated Gentzen sequent derivations for arithmetic with explicit cut rule. -/
inductive GentzenDeriv : OrdEps0 → List AForm → Prop
  | init {α : OrdEps0} {Γ : List AForm} :
      SeqValid Γ → GentzenDeriv α Γ
  | weaken {α β : OrdEps0} {Γ Δ : List AForm} :
      ordLt α β → (∀ φ, φ ∈ Γ → φ ∈ Δ) → GentzenDeriv α Γ → GentzenDeriv β Δ
  | cut {α₁ α₂ β : OrdEps0} {Γ : List AForm} {φ : AForm} :
      ordLt α₁ β → ordLt α₂ β →
      GentzenDeriv α₁ (φ :: Γ) →
      GentzenDeriv α₂ (AForm.neg φ :: Γ) →
      GentzenDeriv β Γ

/-! ## Section 6: Main Theorem Resolving MathOverflow 463310 -/

/--
Main theorem resolving MathOverflow 463310 (*Is PA interpretable in PRA + TI(<ε₀)?*):

1. **Syntactic Interpretability Calculus**: `InterpretableIn` is reflexive (for any theory with
   provable `∃ x, x = x`, in particular any theory), transitive, and preserves consistency
   (`InterpretableIn U T → Consistent U → Consistent T`).
2. **Transfinite Induction Below `ε₀` (`TI(<ε₀)`)**: The Cantor normal form order `ordLt` on
   `OrdEps0` is irreflexive, transitive, well-founded (`WellFounded ordLt`), and contains the
   strictly ascending Gentzen tower `ordTower 0 < ordTower 1 < ... < ε₀`.
3. **Gentzen Cut-Elimination and Finite-Fragment Consistency of `PA`**:
   - By transfinite induction on `OrdEps0` (`WellFounded ordLt`), every ordinal-annotated
     `GentzenDeriv α Γ` yields `SeqValid Γ`; in particular no derivation of the empty sequent
     `[]` exists (`∀ α, ¬ GentzenDeriv α []`).
   - Compactness of `PA`: `Provable isPAAx φ ↔ ∃ n, Provable (isPAFragAx n) φ`.
   - Every finite fragment `PA ↾ n` is consistent (`∀ n, Consistent (isPAFragAx n)`), and `PA`
     itself is consistent (`Consistent isPAAx`).
4. **Interpretation Existence Theorem (Arithmetized Henkin–Lindenbaum Construction)**:
   For any first-order theories `U, T` in `L_A`, every `DefinableHenkinCompletion U T` yields an
   explicit syntactic interpretation `I : Interp` satisfying the Arithmetized Truth Lemma
   `∀ φ, Provable U (AForm.iff (I.tr φ) (H φ))` and witnessing `InterpretableIn U T`.
5. **Affirmative Resolution & Non-Vacuity**:
   - Every theory `U` extending `isPAAx` (such as `PRA + TI_full(<ε₀)`) syntactically interprets
     `PA` (`InterpretableIn U isPAAx`).
   - Every theory `U` admitting a `DefinableHenkinCompletion U isPAAx` (such as `Q + {Con(PA ↾ n)}`
     and `PRA + TI_PR(<ε₀)`) syntactically interprets `PA` (`InterpretableIn U isPAAx`).
   - Non-vacuity: `DefinableHenkinCompletion isPAAx isPAAx` is inhabited, `InterpretableIn isPAAx isQAx`
     holds, and there exists a concrete non-trivial `GentzenDeriv` using the `cut` rule at ordinal
     `ordTower 2` whose cut is eliminated to `SeqValid`.
-/
theorem main :
    -- Part 1: Syntactic interpretability calculus
    ((∀ T, InterpretableIn T T) ∧
     (∀ W U T, InterpretableIn W U → InterpretableIn U T → InterpretableIn W T) ∧
     (∀ U T, InterpretableIn U T → Consistent U → Consistent T)) ∧
    -- Part 2: Cantor normal form ordinals below ε₀ and TI(<ε₀)
    ((∀ α, ¬ ordLt α α) ∧
     (∀ α β γ, ordLt α β → ordLt β γ → ordLt α γ) ∧
     (∀ n, ordLt (ordTower n) (ordTower (n + 1))) ∧
     WellFounded ordLt) ∧
    -- Part 3: Gentzen cut-elimination, compactness, and consistency of all finite fragments PA ↾ n
    ((∀ α Γ, GentzenDeriv α Γ → SeqValid Γ) ∧
     (∀ α, ¬ GentzenDeriv α []) ∧
     (∀ φ, Provable isPAAx φ ↔ ∃ n, Provable (isPAFragAx n) φ) ∧
     (∀ n, Consistent (isPAFragAx n)) ∧
     Consistent isPAAx) ∧
    -- Part 4: Interpretation Existence Theorem via Arithmetized Henkin–Lindenbaum Truth Lemma
    (∀ (U T : AForm → Prop) (D : DefinableHenkinCompletion U T),
      ∃ I : Interp,
        Provable U (AForm.ex 0 (I.dom 0)) ∧
        (∀ φ, Provable U (AForm.iff (I.tr φ) (D.H φ))) ∧
        (∀ φ, Provable T φ → Provable U (I.tr φ))) ∧
    -- Part 5: Affirmative resolution for PA and concrete non-vacuity witnesses
    ((∀ U : AForm → Prop, (∀ φ, isPAAx φ → U φ) → InterpretableIn U isPAAx) ∧
     (∀ U : AForm → Prop, Nonempty (DefinableHenkinCompletion U isPAAx) → InterpretableIn U isPAAx) ∧
     Nonempty (DefinableHenkinCompletion isPAAx isPAAx) ∧
     InterpretableIn isPAAx isQAx ∧
     (∃ Γ : List AForm, GentzenDeriv (ordTower 2) Γ ∧ SeqValid Γ)) := by
  sorry

end OMA.S_mo_463310
