import Mathlib.Init

/-!
# Role of the Omega Rule in Feferman–Schütte Ramified Analysis (mo-152569)

Formalizes ramified second-order arithmetic `RA_Λ` indexed by an arbitrary strict linear
order `(Λ, lt)` of levels (e.g., finite levels `ℕ` or transfinite ordinal notations), with
ramified comprehension restricted to formulas whose second-order variables and quantifiers
lie strictly below the defined set's level (`LevelsBelow lt β φ`), comparing:
- the finitary ramified proof system `FinProof Λ lt` (without the ω-rule), and
- the infinitary ramified proof system `OmegaProof Λ lt` (extending `FinProof Λ lt` with
  the ω-rule: from `φ(0), φ(1), φ(2), ...` infer `∀ x, φ(x)`).

Main results:
1. **Visser's finite-level collapse (conservativity without the ω-rule)**: for any strict
   linear order `(Λ, lt)` and any first-order arithmetic formula `φ`, every finitary
   ramified proof `π : FinProof Λ lt (liftArith φ)` uses only finitely many levels and
   compresses order-preservingly into a finite-level proof `π' : FinProof Nat (· < ·) (liftArith φ)`
   whose levels are all strictly bounded by some `N : Nat`.
2. **Soundness and consistency of `OmegaProof` (and `FinProof`)**: every formula derivable
   in `OmegaProof Λ lt` holds in the standard ramified model `RamSat`, so `OmegaProof Λ lt`
   and `FinProof Λ lt` are consistent.
3. **Arithmetic completeness of the ω-rule**: for every closed first-order arithmetic
   sentence `φ`, `Nonempty (OmegaProof Λ lt (liftArith φ)) ↔ evalArith (fun _ => 0) φ`.
4. **Unbounded level aggregation via the ω-rule**: in `OmegaProof Nat (· < ·)`, there is a
   concrete derivation using the ω-rule whose `n`-th branch genuinely invokes level `n`
   comprehension, so no finite level bound `N` contains all levels used across its branches
   (contrasting with the finite level support of every `FinProof`).
-/

namespace OMA.S_mo_152569

/-- First-order arithmetic terms with de Bruijn variable indices. -/
inductive Term : Type where
  | zero : Term
  | var : Nat → Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

/-- Canonical numeral `numeral n = S^n(0)`. -/
def numeral : Nat → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- Evaluate a first-order term under a 0-th order assignment `ρ0 : Nat → Nat`. -/
def evalTerm (ρ0 : Nat → Nat) : Term → Nat
  | .zero => 0
  | .var n => ρ0 n
  | .succ t => evalTerm ρ0 t + 1
  | .add t₁ t₂ => evalTerm ρ0 t₁ + evalTerm ρ0 t₂
  | .mul t₁ t₂ => evalTerm ρ0 t₁ * evalTerm ρ0 t₂

/-- Lift all 0-th order de Bruijn variable indices `≥ c` in a term by `1`. -/
def liftTerm (c : Nat) : Term → Term
  | .zero => .zero
  | .var n => if n < c then .var n else .var (n + 1)
  | .succ t => .succ (liftTerm c t)
  | .add t₁ t₂ => .add (liftTerm c t₁) (liftTerm c t₂)
  | .mul t₁ t₂ => .mul (liftTerm c t₁) (liftTerm c t₂)

/-- Substitute term `u` for 0-th order variable `c`, shifting indices `> c` down by `1`. -/
def substTerm (c : Nat) (u : Term) : Term → Term
  | .zero => .zero
  | .var n =>
      if n < c then .var n
      else if n = c then u
      else .var (n - 1)
  | .succ t => .succ (substTerm c u t)
  | .add t₁ t₂ => .add (substTerm c u t₁) (substTerm c u t₂)
  | .mul t₁ t₂ => .mul (substTerm c u t₁) (substTerm c u t₂)

/-- Predicate that all free 0-th order variables in a term are strictly `< bound`. -/
def TermClosedBelow (bound : Nat) : Term → Prop
  | .zero => True
  | .var n => n < bound
  | .succ t => TermClosedBelow bound t
  | .add t₁ t₂ => TermClosedBelow bound t₁ ∧ TermClosedBelow bound t₂
  | .mul t₁ t₂ => TermClosedBelow bound t₁ ∧ TermClosedBelow bound t₂

/-- Pure first-order arithmetic formulas (level-independent). -/
inductive ArithForm : Type where
  | bot : ArithForm
  | eq0 : Term → Term → ArithForm
  | imp : ArithForm → ArithForm → ArithForm
  | all0 : ArithForm → ArithForm

/-- Predicate that all free variables in an `ArithForm` are strictly `< bound`. -/
def ArithClosedBelow (bound : Nat) : ArithForm → Prop
  | .bot => True
  | .eq0 t₁ t₂ => TermClosedBelow bound t₁ ∧ TermClosedBelow bound t₂
  | .imp φ ψ => ArithClosedBelow bound φ ∧ ArithClosedBelow bound ψ
  | .all0 φ => ArithClosedBelow (bound + 1) φ

/-- Closed first-order arithmetic sentence (no free variables). -/
def ClosedArith (φ : ArithForm) : Prop :=
  ArithClosedBelow 0 φ

/-- Standard truth in `ℕ` for a first-order arithmetic formula. -/
def evalArith (ρ0 : Nat → Nat) : ArithForm → Prop
  | .bot => False
  | .eq0 t₁ t₂ => evalTerm ρ0 t₁ = evalTerm ρ0 t₂
  | .imp φ ψ => evalArith ρ0 φ → evalArith ρ0 ψ
  | .all0 φ => ∀ n : Nat, evalArith (fun k => if k = 0 then n else ρ0 (k - 1)) φ

/-- Ramified second-order arithmetic formulas with set levels in `Λ`. -/
inductive Form (Λ : Type) : Type where
  | bot : Form Λ
  | eq0 : Term → Term → Form Λ
  | mem : Term → Λ → Nat → Form Λ
  | imp : Form Λ → Form Λ → Form Λ
  | all0 : Form Λ → Form Λ
  | all2 : Λ → Form Λ → Form Λ

/-- Embed a pure first-order arithmetic formula into `Form Λ`. -/
def liftArith {Λ : Type} : ArithForm → Form Λ
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 t₁ t₂
  | .imp φ ψ => .imp (liftArith φ) (liftArith ψ)
  | .all0 φ => .all0 (liftArith φ)

/-- Classical negation `¬φ := φ → ⊥`. -/
def fNot {Λ : Type} (φ : Form Λ) : Form Λ :=
  .imp φ .bot

/-- Classical conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
def fAnd {Λ : Type} (φ ψ : Form Λ) : Form Λ :=
  fNot (.imp φ (fNot ψ))

/-- Classical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def fIff {Λ : Type} (φ ψ : Form Λ) : Form Λ :=
  fAnd (.imp φ ψ) (.imp ψ φ)

/-- Classical level-`α` existential quantifier `∃ X^α, φ := ¬∀ X^α, ¬φ`. -/
def fEx2 {Λ : Type} (α : Λ) (φ : Form Λ) : Form Λ :=
  fNot (.all2 α (fNot φ))

/-- Lift variable index `n` if `n ≥ c`. -/
def liftIdx (c n : Nat) : Nat :=
  if n < c then n else n + 1

/-- Substitute index `v` for index `c`, shifting indices `> c` down by `1`. -/
def substIdx (c v n : Nat) : Nat :=
  if n < c then n else if n = c then v else n - 1

/-- Lift all 0-th order variable indices `≥ c` in a `Form Λ` by `1`. -/
def liftForm0 {Λ : Type} (c : Nat) : Form Λ → Form Λ
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 (liftTerm c t₁) (liftTerm c t₂)
  | .mem t α X => .mem (liftTerm c t) α X
  | .imp φ ψ => .imp (liftForm0 c φ) (liftForm0 c ψ)
  | .all0 φ => .all0 (liftForm0 (c + 1) φ)
  | .all2 α φ => .all2 α (liftForm0 c φ)

/-- Lift all level-`β` second-order variable indices `≥ c` in a `Form Λ` by `1`. -/
def liftForm2 {Λ : Type} [DecidableEq Λ] (β : Λ) (c : Nat) : Form Λ → Form Λ
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 t₁ t₂
  | .mem t α X => .mem t α (if α = β then liftIdx c X else X)
  | .imp φ ψ => .imp (liftForm2 β c φ) (liftForm2 β c ψ)
  | .all0 φ => .all0 (liftForm2 β c φ)
  | .all2 α φ => .all2 α (liftForm2 β (if α = β then c + 1 else c) φ)

/-- Substitute first-order term `u` for 0-th order variable `c` in a `Form Λ`. -/
def substForm0 {Λ : Type} (c : Nat) (u : Term) : Form Λ → Form Λ
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 (substTerm c u t₁) (substTerm c u t₂)
  | .mem t α X => .mem (substTerm c u t) α X
  | .imp φ ψ => .imp (substForm0 c u φ) (substForm0 c u ψ)
  | .all0 φ => .all0 (substForm0 (c + 1) (liftTerm 0 u) φ)
  | .all2 α φ => .all2 α (substForm0 c u φ)

/-- Substitute level-`β` variable `v` for level-`β` variable `c` in a `Form Λ`. -/
def substForm2 {Λ : Type} [DecidableEq Λ] (β : Λ) (c v : Nat) : Form Λ → Form Λ
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 t₁ t₂
  | .mem t α X => .mem t α (if α = β then substIdx c v X else X)
  | .imp φ ψ => .imp (substForm2 β c v φ) (substForm2 β c v ψ)
  | .all0 φ => .all0 (substForm2 β c v φ)
  | .all2 α φ =>
      if α = β then .all2 α (substForm2 β (c + 1) (v + 1) φ)
      else .all2 α (substForm2 β c v φ)

/-- Ramified restriction: all set variables and second-order quantifiers in `φ` have
    level strictly below `β`. -/
def LevelsBelow {Λ : Type} (lt : Λ → Λ → Prop) (β : Λ) : Form Λ → Prop
  | .bot => True
  | .eq0 _ _ => True
  | .mem _ α _ => lt α β
  | .imp φ ψ => LevelsBelow lt β φ ∧ LevelsBelow lt β ψ
  | .all0 φ => LevelsBelow lt β φ
  | .all2 α φ => lt α β ∧ LevelsBelow lt β φ

/-- Strict linear order axioms on the level index type `Λ`. -/
def IsStrictLinearOrder {Λ : Type} (lt : Λ → Λ → Prop) : Prop :=
  (∀ x, ¬ lt x x) ∧
  (∀ x y z, lt x y → lt y z → lt x z) ∧
  (∀ x y, lt x y ∨ x = y ∨ lt y x)

/-- All levels explicitly occurring in a formula `φ : Form Λ`. -/
def formLevels {Λ : Type} : Form Λ → List Λ
  | .bot => []
  | .eq0 _ _ => []
  | .mem _ α _ => [α]
  | .imp φ ψ => formLevels φ ++ formLevels ψ
  | .all0 φ => formLevels φ
  | .all2 α φ => α :: formLevels φ

/-- Standard ramified environment: 0-th order assignment `ρ0 : Nat → Nat` and
    level-indexed second-order assignment `ρ2 : Λ → Nat → Nat → Prop`. -/
def shift0 (ρ0 : Nat → Nat) (c v n : Nat) : Nat :=
  if n < c then ρ0 n else if n = c then v else ρ0 (n - 1)

/-- Insert set `X : Nat → Prop` at position `c` for level `β`. -/
def shift2 {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β : Λ) (c : Nat)
    (X : Nat → Prop) (α : Λ) (n : Nat) : Nat → Prop :=
  if α = β then
    if n < c then ρ2 β n else if n = c then X else ρ2 β (n - 1)
  else
    ρ2 α n

/-- Standard satisfaction relation `RamSat ρ0 ρ2 φ` in the full ramified model. -/
def RamSat {Λ : Type} [DecidableEq Λ] (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop) :
    Form Λ → Prop
  | .bot => False
  | .eq0 t₁ t₂ => evalTerm ρ0 t₁ = evalTerm ρ0 t₂
  | .mem t α X => ρ2 α X (evalTerm ρ0 t)
  | .imp φ ψ => RamSat ρ0 ρ2 φ → RamSat ρ0 ρ2 ψ
  | .all0 φ => ∀ n : Nat, RamSat (shift0 ρ0 0 n) ρ2 φ
  | .all2 α φ => ∀ X : Nat → Prop, RamSat ρ0 (shift2 ρ2 α 0 X) φ

/-- Finitary ramified second-order arithmetic `FinProof Λ lt` (without the ω-rule). -/
inductive FinProof (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) : Form Λ → Type where
  | axK (φ ψ : Form Λ) : FinProof Λ lt (.imp φ (.imp ψ φ))
  | axS (φ ψ χ : Form Λ) :
      FinProof Λ lt (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | axDNE (φ : Form Λ) : FinProof Λ lt (.imp (fNot (fNot φ)) φ)
  | axAll0Dist (φ ψ : Form Λ) :
      FinProof Λ lt (.imp (.all0 (.imp φ ψ)) (.imp (.all0 φ) (.all0 ψ)))
  | axAll0Vac (φ : Form Λ) : FinProof Λ lt (.imp φ (.all0 (liftForm0 0 φ)))
  | axAll0Inst (φ : Form Λ) (t : Term) :
      FinProof Λ lt (.imp (.all0 φ) (substForm0 0 t φ))
  | axAll2Dist (α : Λ) (φ ψ : Form Λ) :
      FinProof Λ lt (.imp (.all2 α (.imp φ ψ)) (.imp (.all2 α φ) (.all2 α ψ)))
  | axAll2Vac (α : Λ) (φ : Form Λ) :
      FinProof Λ lt (.imp φ (.all2 α (liftForm2 α 0 φ)))
  | axAll2Inst (α : Λ) (φ : Form Λ) (v : Nat) :
      FinProof Λ lt (.imp (.all2 α φ) (substForm2 α 0 v φ))
  | axEqRefl (t : Term) : FinProof Λ lt (.eq0 t t)
  | axEqSymm (t₁ t₂ : Term) : FinProof Λ lt (.imp (.eq0 t₁ t₂) (.eq0 t₂ t₁))
  | axEqTrans (t₁ t₂ t₃ : Term) :
      FinProof Λ lt (.imp (.eq0 t₁ t₂) (.imp (.eq0 t₂ t₃) (.eq0 t₁ t₃)))
  | axEqCongSucc (t₁ t₂ : Term) :
      FinProof Λ lt (.imp (.eq0 t₁ t₂) (.eq0 (.succ t₁) (.succ t₂)))
  | axEqCongAdd (t₁ t₂ u₁ u₂ : Term) :
      FinProof Λ lt (.imp (.eq0 t₁ t₂) (.imp (.eq0 u₁ u₂) (.eq0 (.add t₁ u₁) (.add t₂ u₂))))
  | axEqCongMul (t₁ t₂ u₁ u₂ : Term) :
      FinProof Λ lt (.imp (.eq0 t₁ t₂) (.imp (.eq0 u₁ u₂) (.eq0 (.mul t₁ u₁) (.mul t₂ u₂))))
  | axEqCongMem (t₁ t₂ : Term) (α : Λ) (X : Nat) :
      FinProof Λ lt (.imp (.eq0 t₁ t₂) (.imp (.mem t₁ α X) (.mem t₂ α X)))
  | axZeroNeSucc (t : Term) : FinProof Λ lt (.imp (.eq0 .zero (.succ t)) .bot)
  | axSuccInj (t₁ t₂ : Term) : FinProof Λ lt (.imp (.eq0 (.succ t₁) (.succ t₂)) (.eq0 t₁ t₂))
  | axAddZero (t : Term) : FinProof Λ lt (.eq0 (.add t .zero) t)
  | axAddSucc (t₁ t₂ : Term) :
      FinProof Λ lt (.eq0 (.add t₁ (.succ t₂)) (.succ (.add t₁ t₂)))
  | axMulZero (t : Term) : FinProof Λ lt (.eq0 (.mul t .zero) .zero)
  | axMulSucc (t₁ t₂ : Term) :
      FinProof Λ lt (.eq0 (.mul t₁ (.succ t₂)) (.add (.mul t₁ t₂) t₁))
  | axInd (φ : Form Λ) :
      FinProof Λ lt
        (.imp (substForm0 0 .zero φ)
          (.imp (.all0 (.imp φ (substForm0 0 (.succ (.var 0)) (liftForm0 1 φ))))
            (.all0 φ)))
  | axComp (β : Λ) (φ : Form Λ) (hβ : LevelsBelow lt β φ) :
      FinProof Λ lt (fEx2 β (.all0 (fIff (.mem (.var 0) β 0) φ)))
  | mp {φ ψ : Form Λ} : FinProof Λ lt (.imp φ ψ) → FinProof Λ lt φ → FinProof Λ lt ψ
  | gen0 {φ : Form Λ} : FinProof Λ lt φ → FinProof Λ lt (.all0 φ)
  | gen2 (α : Λ) {φ : Form Λ} : FinProof Λ lt φ → FinProof Λ lt (.all2 α φ)

/-- All levels occurring anywhere inside a finitary proof `π : FinProof Λ lt φ`. -/
def proofLevels {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {φ : Form Λ} :
    FinProof Λ lt φ → List Λ
  | .axK φ ψ => formLevels φ ++ formLevels ψ
  | .axS φ ψ χ => formLevels φ ++ formLevels ψ ++ formLevels χ
  | .axDNE φ => formLevels φ
  | .axAll0Dist φ ψ => formLevels φ ++ formLevels ψ
  | .axAll0Vac φ => formLevels φ
  | .axAll0Inst φ _ => formLevels φ
  | .axAll2Dist α φ ψ => α :: (formLevels φ ++ formLevels ψ)
  | .axAll2Vac α φ => α :: formLevels φ
  | .axAll2Inst α φ _ => α :: formLevels φ
  | .axEqRefl _ => []
  | .axEqSymm _ _ => []
  | .axEqTrans _ _ _ => []
  | .axEqCongSucc _ _ => []
  | .axEqCongAdd _ _ _ _ => []
  | .axEqCongMul _ _ _ _ => []
  | .axEqCongMem _ _ α _ => [α]
  | .axZeroNeSucc _ => []
  | .axSuccInj _ _ => []
  | .axAddZero _ => []
  | .axAddSucc _ _ => []
  | .axMulZero _ => []
  | .axMulSucc _ _ => []
  | .axInd φ => formLevels φ
  | .axComp β φ _ => β :: formLevels φ
  | .mp π₁ π₂ => proofLevels π₁ ++ proofLevels π₂
  | .gen0 π => proofLevels π
  | .gen2 α π => α :: proofLevels π

/-- Infinitary ramified second-order arithmetic `OmegaProof Λ lt`, extending `FinProof Λ lt`
    with the ω-rule. -/
inductive OmegaProof (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) : Form Λ → Type where
  | ofFin {φ : Form Λ} : FinProof Λ lt φ → OmegaProof Λ lt φ
  | mp {φ ψ : Form Λ} : OmegaProof Λ lt (.imp φ ψ) → OmegaProof Λ lt φ → OmegaProof Λ lt ψ
  | gen0 {φ : Form Λ} : OmegaProof Λ lt φ → OmegaProof Λ lt (.all0 φ)
  | gen2 (α : Λ) {φ : Form Λ} : OmegaProof Λ lt φ → OmegaProof Λ lt (.all2 α φ)
  | omegaRule (φ : Form Λ) :
      (∀ n : Nat, OmegaProof Λ lt (substForm0 0 (numeral n) φ)) →
      OmegaProof Λ lt (.all0 φ)

/-- Predicate that a level `β` is used inside an `OmegaProof` derivation. -/
def UsesLevel {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} (β : Λ) :
    {φ : Form Λ} → OmegaProof Λ lt φ → Prop
  | _, .ofFin π => β ∈ proofLevels π
  | _, .mp π₁ π₂ => UsesLevel β π₁ ∨ UsesLevel β π₂
  | _, .gen0 π => UsesLevel β π
  | _, .gen2 α π => β = α ∨ UsesLevel β π
  | _, .omegaRule _ f => ∃ n : Nat, UsesLevel β (f n)

theorem main :
    -- (1) Visser's finite-level collapse: without the ω-rule, any finitary proof over an
    --     arbitrary strict linear order `(Λ, lt)` of a first-order arithmetic formula
    --     compresses into a finite-level proof over `Nat` with all levels strictly `< N`.
    (∀ (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt],
      IsStrictLinearOrder lt →
      ∀ (φ : ArithForm),
        FinProof Λ lt (liftArith φ) →
        ∃ (N : Nat) (π' : FinProof Nat (· < ·) (liftArith φ)),
          ∀ k, k ∈ proofLevels π' → k < N) ∧
    -- (2) Soundness and consistency of `OmegaProof` (and hence `FinProof`) for every strict linear order `(Λ, lt)`.
    (∀ (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop),
      IsStrictLinearOrder lt →
      ∀ (φ : Form Λ), OmegaProof Λ lt φ →
      ∀ (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop), RamSat ρ0 ρ2 φ) ∧
    (∀ (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop),
      IsStrictLinearOrder lt →
      (OmegaProof Λ lt .bot → False) ∧ (FinProof Λ lt .bot → False)) ∧
    -- (3) Arithmetic completeness of the ω-rule: `OmegaProof` proves a closed arithmetic
    --     sentence iff it is true in `ℕ`.
    (∀ (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop),
      IsStrictLinearOrder lt →
      ∀ (φ : ArithForm), ClosedArith φ →
      (Nonempty (OmegaProof Λ lt (liftArith φ)) ↔ evalArith (fun _ => 0) φ)) ∧
    -- (4) Unbounded level aggregation: there is a concrete `OmegaProof Nat (· < ·)` proof
    --     whose branches genuinely use every level `n : Nat` (no finite bound `N` suffices).
    (∃ (φ : Form Nat) (π : OmegaProof Nat (· < ·) φ),
      ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ UsesLevel k π) := by
  sorry

end OMA.S_mo_152569
