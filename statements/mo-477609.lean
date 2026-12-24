import Mathlib.Init

/-!
# Läuchli's "Intermediate Thing" in Abstract Realizability (MO-477609)

Formalizes Läuchli's abstract realizability semantics (1970, p. 230) over countable disjoint
sets of atomic proof tokens `Π = Nat` and universe names `Γ = Nat`, and characterizes the
unrestricted realizability logic `LauchliInterm` (`∃ Θ ∈ S(A), ∀ p, Θ ∈ p[A]`):

1. **Exact Classical Case (`∀ p ∃ Θ`)**: Dropping the uniformity requirement yields exact
   classical Tarski validity over `Γ = Nat` (`ClassicalLauchliValid A ↔ TarskiValid A`),
   and every formula in `LauchliInterm` is classically valid.
2. **Intuitionistic Predicate Logic Soundness**: Every closed theorem of intuitionistic
   first-order predicate calculus (`IQC`) belongs to `LauchliInterm`, and `LauchliInterm`
   is closed under Modus Ponens.
3. **Constructive Structural Properties**: `LauchliInterm` satisfies both the Disjunction
   Property (`DP`) and the Existence Property (`EP`).
4. **Negative-Fragment Collapse & Intermediate Schemata**: Every negative formula `H` is
   proof-irrelevant (`p[H] = ∅ ∨ p[H] = S(H)`), so `LauchliInterm` coincides with classical
   validity on negative formulas and validates Double Negation Shift (`DNS`), Generalized
   Kreisel-Putnam (`KP_H`), Generalized Independence of Premise (`IP_H`), the Constant
   Domain schema (`CD`), and Scott's Axiom.
5. **Strict Inclusion `IQC ⊊ LauchliInterm`**: Both Läuchli's Constant Domain formula
   `∀ v (R(v) ∨ Q) → (∀ v R(v) ∨ Q)` and Kreisel-Putnam's propositional formula belong to
   `LauchliInterm` but are unprovable in `IQC` (refuted by finite Kripke countermodels).
6. **Strict Inclusion `LauchliInterm ⊊ CPC`**: Excluded Middle (`Q ∨ ¬ Q`), Weak Excluded
   Middle (`¬ Q ∨ ¬¬ Q`), Double Negation Elimination (`¬¬ Q → Q`), Peirce's Law, and
   Dummett's Linearity are all classically valid (`TarskiValid`) yet fail in `LauchliInterm`.
-/

namespace OMA.S_mo_477609

/-- First-order formulas over predicate symbols `r : Nat` and variables `v : Nat`. -/
inductive Form where
  | bot : Form
  | atom : Nat → List Nat → Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | imp : Form → Form → Form
  | all : Nat → Form → Form
  | ex : Nat → Form → Form
  deriving DecidableEq

/-- Intuitionistic negation `¬ A := A → ⊥`. -/
def neg (A : Form) : Form :=
  Form.imp A Form.bot

/-- Boolean test for whether variable `v` occurs free in formula `A`. -/
def freeIn (v : Nat) : Form → Bool
  | Form.bot => false
  | Form.atom _ args => args.any (fun x => decide (x = v))
  | Form.and A B => freeIn v A || freeIn v B
  | Form.or A B => freeIn v A || freeIn v B
  | Form.imp A B => freeIn v A || freeIn v B
  | Form.all x A => if x = v then false else freeIn v A
  | Form.ex x A => if x = v then false else freeIn v A

/-- A formula is closed (a sentence) if it has no free variables. -/
def Closed (A : Form) : Prop :=
  ∀ v : Nat, freeIn v A = false

/-- Substitute variable `v` by variable `w` in a list of variables. -/
def substList (v w : Nat) (args : List Nat) : List Nat :=
  args.map (fun x => if x = v then w else x)

/-- Substitute free occurrences of `v` by `w` in formula `A`. -/
def substVar (v w : Nat) : Form → Form
  | Form.bot => Form.bot
  | Form.atom r args => Form.atom r (substList v w args)
  | Form.and A B => Form.and (substVar v w A) (substVar v w B)
  | Form.or A B => Form.or (substVar v w A) (substVar v w B)
  | Form.imp A B => Form.imp (substVar v w A) (substVar v w B)
  | Form.all x A => if x = v then Form.all x A else Form.all x (substVar v w A)
  | Form.ex x A => if x = v then Form.ex x A else Form.ex x (substVar v w A)

/-- Capture-avoidance test: `w` is free for `v` in formula `A`. -/
def freeFor (v w : Nat) : Form → Bool
  | Form.bot => true
  | Form.atom _ _ => true
  | Form.and A B => freeFor v w A && freeFor v w B
  | Form.or A B => freeFor v w A && freeFor v w B
  | Form.imp A B => freeFor v w A && freeFor v w B
  | Form.all x A =>
      if x = v then true
      else if freeIn v A then decide (x ≠ w) && freeFor v w A
      else true
  | Form.ex x A =>
      if x = v then true
      else if freeIn v A then decide (x ≠ w) && freeFor v w A
      else true

/-- Läuchli's set `S(A)` of possible proofs of `A` over `Π = Nat` and `Γ = Nat`. -/
def ProofSpace : Form → Type
  | Form.bot => Nat
  | Form.atom _ _ => Nat
  | Form.and A B => ProofSpace A × ProofSpace B
  | Form.or A B => Sum (ProofSpace A) (ProofSpace B)
  | Form.imp A B => ProofSpace A → ProofSpace B
  | Form.all _ A => Nat → ProofSpace A
  | Form.ex _ A => Nat × ProofSpace A

/-- Variable environment `ρ : Var → Γ`. -/
abbrev Env := Nat → Nat

/-- Update variable environment `ρ` at variable `v` with universe element `c`. -/
def updateEnv (ρ : Env) (v c : Nat) : Env :=
  fun x => if x = v then c else ρ x

/-- A Läuchli proof assignment `p` mapping each predicate and tuple in `Γ*` to a subset of `Π`. -/
abbrev ProofAssign := Nat → List Nat → Nat → Prop

/-- Läuchli realizability membership `θ ∈ p_ρ[A]`. -/
def Realizes (p : ProofAssign) (ρ : Env) : (A : Form) → ProofSpace A → Prop
  | Form.bot, _ => False
  | Form.atom r args, θ => p r (args.map ρ) θ
  | Form.and A B, θ => Realizes p ρ A θ.1 ∧ Realizes p ρ B θ.2
  | Form.or A B, θ =>
      match θ with
      | Sum.inl a => Realizes p ρ A a
      | Sum.inr b => Realizes p ρ B b
  | Form.imp A B, θ => ∀ x : ProofSpace A, Realizes p ρ A x → Realizes p ρ B (θ x)
  | Form.all v A, θ => ∀ c : Nat, Realizes p (updateEnv ρ v c) A (θ c)
  | Form.ex v A, θ => Realizes p (updateEnv ρ v θ.1) A θ.2

/-- Läuchli's "intermediate thing": `⋂_{p, ρ} p_ρ[A] ≠ ∅` (unrestricted `∃ Θ ∀ p`). -/
def LauchliInterm (A : Form) : Prop :=
  ∃ θ : ProofSpace A, ∀ (p : ProofAssign) (ρ : Env), Realizes p ρ A θ

/-- Läuchli's reversed-quantifier condition `∀ p ∃ Θ ∈ p[A]`. -/
def ClassicalLauchliValid (A : Form) : Prop :=
  ∀ (p : ProofAssign) (ρ : Env), ∃ θ : ProofSpace A, Realizes p ρ A θ

/-- Classical Tarski interpretation over domain `Γ = Nat`. -/
abbrev TarskiModel := Nat → List Nat → Prop

/-- Classical Tarski satisfaction `M, ρ ⊨ A` over domain `Γ = Nat`. -/
def TarskiSat (M : TarskiModel) (ρ : Env) : Form → Prop
  | Form.bot => False
  | Form.atom r args => M r (args.map ρ)
  | Form.and A B => TarskiSat M ρ A ∧ TarskiSat M ρ B
  | Form.or A B => TarskiSat M ρ A ∨ TarskiSat M ρ B
  | Form.imp A B => TarskiSat M ρ A → TarskiSat M ρ B
  | Form.all v A => ∀ c : Nat, TarskiSat M (updateEnv ρ v c) A
  | Form.ex v A => ∃ c : Nat, TarskiSat M (updateEnv ρ v c) A

/-- Classical validity over domain `Γ = Nat`. -/
def TarskiValid (A : Form) : Prop :=
  ∀ (M : TarskiModel) (ρ : Env), TarskiSat M ρ A

/-- Syntactic negative formulas (built from `⊥`, `→` with negative consequent, `∧`, `∀`). -/
inductive IsNegative : Form → Prop where
  | bot : IsNegative Form.bot
  | imp (A B : Form) : IsNegative B → IsNegative (Form.imp A B)
  | and (A B : Form) : IsNegative A → IsNegative B → IsNegative (Form.and A B)
  | all (v : Nat) (A : Form) : IsNegative A → IsNegative (Form.all v A)

/-- Hilbert-style Intuitionistic First-Order Predicate Calculus (`IQC`). -/
inductive IQC : Form → Prop where
  | axK (A B : Form) : IQC (Form.imp A (Form.imp B A))
  | axS (A B C : Form) :
      IQC (Form.imp (Form.imp A (Form.imp B C)) (Form.imp (Form.imp A B) (Form.imp A C)))
  | axAndI (A B : Form) : IQC (Form.imp A (Form.imp B (Form.and A B)))
  | axAndEL (A B : Form) : IQC (Form.imp (Form.and A B) A)
  | axAndER (A B : Form) : IQC (Form.imp (Form.and A B) B)
  | axOrIL (A B : Form) : IQC (Form.imp A (Form.or A B))
  | axOrIR (A B : Form) : IQC (Form.imp B (Form.or A B))
  | axOrE (A B C : Form) :
      IQC (Form.imp (Form.imp A C) (Form.imp (Form.imp B C) (Form.imp (Form.or A B) C)))
  | axBotE (A : Form) : IQC (Form.imp Form.bot A)
  | axAllDist (v : Nat) (A B : Form) :
      IQC (Form.imp (Form.all v (Form.imp A B)) (Form.imp (Form.all v A) (Form.all v B)))
  | axAllVac (v : Nat) (A : Form) :
      freeIn v A = false → IQC (Form.imp A (Form.all v A))
  | axAllElim (v w : Nat) (A : Form) :
      freeFor v w A = true → IQC (Form.imp (Form.all v A) (substVar v w A))
  | axExIntro (v w : Nat) (A : Form) :
      freeFor v w A = true → IQC (Form.imp (substVar v w A) (Form.ex v A))
  | axExElim (v : Nat) (A B : Form) :
      freeIn v B = false →
      IQC (Form.imp (Form.all v (Form.imp A B)) (Form.imp (Form.ex v A) B))
  | mp {A B : Form} : IQC (Form.imp A B) → IQC A → IQC B
  | gen (v : Nat) {A : Form} : IQC A → IQC (Form.all v A)

/-- Propositional variable `P`. -/
def propP : Form := Form.atom 0 []

/-- Propositional variable `Q`. -/
def propQ : Form := Form.atom 1 []

/-- Propositional variable `R`. -/
def propR : Form := Form.atom 2 []

/-- Unary predicate `R(v)`. -/
def predR (v : Nat) : Form := Form.atom 3 [v]

/-- Läuchli's Constant Domain witness: `∀ v (R(v) ∨ Q) → (∀ v R(v) ∨ Q)`. -/
def cdFormula : Form :=
  Form.imp (Form.all 0 (Form.or (predR 0) propQ)) (Form.or (Form.all 0 (predR 0)) propQ)

/-- Kreisel-Putnam propositional formula: `(¬ P → (Q ∨ R)) → ((¬ P → Q) ∨ (¬ P → R))`. -/
def kpFormula : Form :=
  Form.imp (Form.imp (neg propP) (Form.or propQ propR))
    (Form.or (Form.imp (neg propP) propQ) (Form.imp (neg propP) propR))

/-- Law of Excluded Middle: `Q ∨ ¬ Q`. -/
def lemFormula : Form :=
  Form.or propQ (neg propQ)

/-- Weak Law of Excluded Middle: `¬ Q ∨ ¬¬ Q`. -/
def wlemFormula : Form :=
  Form.or (neg propQ) (neg (neg propQ))

/-- Double Negation Elimination: `¬¬ Q → Q`. -/
def dneFormula : Form :=
  Form.imp (neg (neg propQ)) propQ

/-- Peirce's Law: `((P → Q) → P) → P`. -/
def peirceFormula : Form :=
  Form.imp (Form.imp (Form.imp propP propQ) propP) propP

/-- Dummett's Linearity: `(P → Q) ∨ (Q → P)`. -/
def dummettFormula : Form :=
  Form.or (Form.imp propP propQ) (Form.imp propQ propP)

/--
Main theorem for MO-477609 (Characterization of Läuchli's "intermediate thing"):

1. `ClassicalLauchliValid A ↔ TarskiValid A`, and `LauchliInterm A → TarskiValid A`.
2. Every closed theorem of `IQC` lies in `LauchliInterm`, and `LauchliInterm` is closed
   under Modus Ponens.
3. `LauchliInterm` satisfies the Disjunction Property and the Existence Property.
4. On negative formulas, `LauchliInterm` coincides with classical `TarskiValid`; in
   particular `LauchliInterm` validates Double Negation Shift (`DNS`), Generalized
   Kreisel-Putnam (`KP_H`), Generalized Independence of Premise (`IP_H`), the Constant
   Domain schema (`CD`), and Scott's Axiom.
5. `IQC ⊊ LauchliInterm`: both `cdFormula` and `kpFormula` lie in `LauchliInterm`
   but are not provable in `IQC`.
6. `LauchliInterm ⊊ CPC`: `lemFormula`, `wlemFormula`, `dneFormula`, `peirceFormula`,
   and `dummettFormula` are all `TarskiValid` yet not in `LauchliInterm`.
-/
theorem main :
    ((∀ A : Form, ClassicalLauchliValid A ↔ TarskiValid A) ∧
      (∀ A : Form, LauchliInterm A → TarskiValid A)) ∧
    ((∀ A : Form, Closed A → IQC A → LauchliInterm A) ∧
      (∀ A B : Form, LauchliInterm (Form.imp A B) → LauchliInterm A → LauchliInterm B)) ∧
    ((∀ A B : Form, LauchliInterm (Form.or A B) → LauchliInterm A ∨ LauchliInterm B) ∧
      (∀ (v : Nat) (A : Form), LauchliInterm (Form.ex v A) →
        ∃ c : Nat, ∃ θ : ProofSpace A, ∀ (p : ProofAssign) (ρ : Env),
          Realizes p (updateEnv ρ v c) A θ)) ∧
    ((∀ A : Form, IsNegative A → (LauchliInterm A ↔ TarskiValid A)) ∧
      (∀ (v : Nat) (A : Form),
        LauchliInterm (Form.imp (Form.all v (neg (neg A))) (neg (neg (Form.all v A))))) ∧
      (∀ H B C : Form, IsNegative H →
        LauchliInterm (Form.imp (Form.imp H (Form.or B C))
          (Form.or (Form.imp H B) (Form.imp H C)))) ∧
      (∀ (v : Nat) (H B : Form), IsNegative H → freeIn v H = false →
        LauchliInterm (Form.imp (Form.imp H (Form.ex v B))
          (Form.ex v (Form.imp H B)))) ∧
      (∀ (v : Nat) (A B : Form), freeIn v B = false →
        LauchliInterm (Form.imp (Form.all v (Form.or A B))
          (Form.or (Form.all v A) B))) ∧
      (∀ A : Form,
        LauchliInterm (Form.imp
          (Form.imp (Form.imp (neg (neg A)) A) (Form.or A (neg A)))
          (Form.or (neg (neg A)) (neg A))))) ∧
    ((LauchliInterm cdFormula ∧ ¬ IQC cdFormula) ∧
      (LauchliInterm kpFormula ∧ ¬ IQC kpFormula)) ∧
    ((TarskiValid lemFormula ∧ ¬ LauchliInterm lemFormula) ∧
      (TarskiValid wlemFormula ∧ ¬ LauchliInterm wlemFormula) ∧
      (TarskiValid dneFormula ∧ ¬ LauchliInterm dneFormula) ∧
      (TarskiValid peirceFormula ∧ ¬ LauchliInterm peirceFormula) ∧
      (TarskiValid dummettFormula ∧ ¬ LauchliInterm dummettFormula)) := by
  sorry

end OMA.S_mo_477609
