import Mathlib.Init

namespace OMA.S_mo_388610

/-!
# Theories of Truth (`mo-388610`)

First-principles formalization of axiomatic and semantic theories of truth in an
arithmetical language `FormT` equipped with a truth predicate `True(t)` and an
explicit computable Gödel diagonalization symbol `diag(t)`:

1. **Injective Gödel coding & constructive Diagonal Lemma**: explicit `encodeForm`
   with computable left-inverse `decodeForm`, yielding fixed points in `stdModel`.
2. **Tarski's Undefinability & Classical Liar Inconsistency**: no base-language
   formula defines truth in `stdModel`, and unrestricted self-applicable Tarski
   biconditionals over `FormT` are syntactically inconsistent.
3. **Soundness, Conservativity of Deflationary/Compositional Truth (`CT⁻`), and
   Global Reflection**: Hilbert soundness (`ProvT → SemConseqT`), semantic
   conservativity of `CTMinusAxioms` over every arithmetic base theory with
   distinct numerals, and consistency (`¬ ProvT Γ .bot`) from global reflection.
4. **Provability-as-Truth (`True_T(⌜φ⌝) := Γ ⊢ φ`)**: distributes over
   conjunction and is consistent whenever `Γ` is consistent, yet strictly fails
   negation-completeness (`¬ True_T(⌜φ⌝) → True_T(⌜¬φ⌝)`) and the disjunction
   property on a concrete consistent incomplete theory `BaseArith`.
5. **Kripke's Strong Kleene (`K₃`) Fixed-Point Theory of Truth**: minimal
   inductive fixed point `(KripkeTrue, KripkeFalse)` that is consistent,
   satisfies full self-applicable T-schema transparency on all `FormT`
   sentences, agrees with classical truth on all base-language sentences, and
   exhibits a strict truth-value gap on the Liar sentence `liarSent`.
-/

/-- Terms of first-order arithmetic augmented with the diagonalization symbol `diag`. -/
inductive ArithTerm : Type where
  | var : Nat → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm
  | diag : ArithTerm → ArithTerm
  deriving DecidableEq

/-- Standard numeral `n̄` representing a natural number `n`. -/
def numeral : Nat → ArithTerm
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- Formulas of the truth-expanded language `L_T` with de Bruijn indices. -/
inductive FormT : Type where
  | eq : ArithTerm → ArithTerm → FormT
  | truth : ArithTerm → FormT
  | bot : FormT
  | imp : FormT → FormT → FormT
  | and : FormT → FormT → FormT
  | or : FormT → FormT → FormT
  | all : FormT → FormT
  deriving DecidableEq

/-- Negation derived from implication and falsum. -/
def neg (φ : FormT) : FormT := .imp φ .bot

/-- Biconditional derived from implication and conjunction. -/
def iffF (φ ψ : FormT) : FormT := .and (.imp φ ψ) (.imp ψ φ)

/-- A formula belongs to the base arithmetical language `L` (contains no `truth`). -/
def IsBaseForm : FormT → Prop
  | .eq _ _ => True
  | .truth _ => False
  | .bot => True
  | .imp φ ψ => IsBaseForm φ ∧ IsBaseForm ψ
  | .and φ ψ => IsBaseForm φ ∧ IsBaseForm ψ
  | .or φ ψ => IsBaseForm φ ∧ IsBaseForm ψ
  | .all φ => IsBaseForm φ

/-- All free variables of a term are strictly below `k`. -/
def TermClosedAt (k : Nat) : ArithTerm → Prop
  | .var i => i < k
  | .zero => True
  | .succ t => TermClosedAt k t
  | .add t u => TermClosedAt k t ∧ TermClosedAt k u
  | .mul t u => TermClosedAt k t ∧ TermClosedAt k u
  | .diag t => TermClosedAt k t

/-- All free variables of a formula are strictly below `k`. -/
def ClosedAt (k : Nat) : FormT → Prop
  | .eq t u => TermClosedAt k t ∧ TermClosedAt k u
  | .truth t => TermClosedAt k t
  | .bot => True
  | .imp φ ψ => ClosedAt k φ ∧ ClosedAt k ψ
  | .and φ ψ => ClosedAt k φ ∧ ClosedAt k ψ
  | .or φ ψ => ClosedAt k φ ∧ ClosedAt k ψ
  | .all φ => ClosedAt (k + 1) φ

/-- A sentence is a formula with no free variables. -/
def IsSentence (φ : FormT) : Prop := ClosedAt 0 φ

/-- Shift free variables `≥ c` up by `1` in a term. -/
def liftTerm (c : Nat) : ArithTerm → ArithTerm
  | .var i => if i < c then .var i else .var (i + 1)
  | .zero => .zero
  | .succ t => .succ (liftTerm c t)
  | .add t u => .add (liftTerm c t) (liftTerm c u)
  | .mul t u => .mul (liftTerm c t) (liftTerm c u)
  | .diag t => .diag (liftTerm c t)

/-- Substitute `s` for variable `k`, decrementing variables `> k`. -/
def substTerm (k : Nat) (s : ArithTerm) : ArithTerm → ArithTerm
  | .var i =>
      if i == k then s
      else if i < k then .var i
      else .var (i - 1)
  | .zero => .zero
  | .succ t => .succ (substTerm k s t)
  | .add t u => .add (substTerm k s t) (substTerm k s u)
  | .mul t u => .mul (substTerm k s t) (substTerm k s u)
  | .diag t => .diag (substTerm k s t)

/-- Capture-avoiding substitution of `s` for de Bruijn variable `k` in a formula. -/
def substForm (k : Nat) (s : ArithTerm) : FormT → FormT
  | .eq t u => .eq (substTerm k s t) (substTerm k s u)
  | .truth t => .truth (substTerm k s t)
  | .bot => .bot
  | .imp φ ψ => .imp (substForm k s φ) (substForm k s ψ)
  | .and φ ψ => .and (substForm k s φ) (substForm k s ψ)
  | .or φ ψ => .or (substForm k s φ) (substForm k s ψ)
  | .all φ => .all (substForm (k + 1) (liftTerm 0 s) φ)

/-- Cantor pairing on natural numbers. -/
def pairNat (a b : Nat) : Nat :=
  ((a + b) * (a + b + 1)) / 2 + b

/-- Helper for inverting Cantor pairing (`k` is the diagonal index `a + b`). -/
def unpairAux (n k : Nat) : Nat × Nat :=
  if h : n < k + 1 then (k - n, n)
  else
    have : n - (k + 1) < n :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) (Nat.not_lt.mp h)) (Nat.zero_lt_succ k)
    unpairAux (n - (k + 1)) (k + 1)
termination_by n

/-- Exact inverse of Cantor pairing. -/
def unpairNat (n : Nat) : Nat × Nat := unpairAux n 0

/-- Explicit injective Gödel coding of terms. -/
def encodeTerm : ArithTerm → Nat
  | .var i => 8 * i + 1
  | .zero => 2
  | .succ t => 8 * encodeTerm t + 3
  | .add t u => 8 * pairNat (encodeTerm t) (encodeTerm u) + 4
  | .mul t u => 8 * pairNat (encodeTerm t) (encodeTerm u) + 5
  | .diag t => 8 * encodeTerm t + 6

/-- Explicit injective Gödel coding of formulas. -/
def encodeForm : FormT → Nat
  | .eq t u => 8 * pairNat (encodeTerm t) (encodeTerm u) + 1
  | .truth t => 8 * encodeTerm t + 2
  | .bot => 3
  | .imp φ ψ => 8 * pairNat (encodeForm φ) (encodeForm ψ) + 4
  | .and φ ψ => 8 * pairNat (encodeForm φ) (encodeForm ψ) + 5
  | .or φ ψ => 8 * pairNat (encodeForm φ) (encodeForm ψ) + 6
  | .all φ => 8 * encodeForm φ + 7

/-- Fuel-bounded decoder for terms. -/
def decodeTermFuel : Nat → Nat → Option ArithTerm
  | 0, _ => none
  | fuel + 1, n =>
      if n == 0 then none
      else
        let tag := (n - 1) % 8
        let payload := (n - 1) / 8
        match tag with
        | 0 => some (.var payload)
        | 1 => if payload == 0 then some .zero else none
        | 2 => (decodeTermFuel fuel payload).map .succ
        | 3 =>
            let p := unpairNat payload
            match decodeTermFuel fuel p.1, decodeTermFuel fuel p.2 with
            | some t, some u => some (.add t u)
            | _, _ => none
        | 4 =>
            let p := unpairNat payload
            match decodeTermFuel fuel p.1, decodeTermFuel fuel p.2 with
            | some t, some u => some (.mul t u)
            | _, _ => none
        | 5 => (decodeTermFuel fuel payload).map .diag
        | _ => none

/-- Total computable left-inverse of `encodeTerm`. -/
def decodeTerm (n : Nat) : Option ArithTerm := decodeTermFuel (n + 1) n

/-- Fuel-bounded decoder for formulas. -/
def decodeFormFuel : Nat → Nat → Option FormT
  | 0, _ => none
  | fuel + 1, n =>
      if n == 0 then none
      else
        let tag := (n - 1) % 8
        let payload := (n - 1) / 8
        match tag with
        | 0 =>
            let p := unpairNat payload
            match decodeTerm p.1, decodeTerm p.2 with
            | some t, some u => some (.eq t u)
            | _, _ => none
        | 1 => (decodeTerm payload).map .truth
        | 2 => if payload == 0 then some .bot else none
        | 3 =>
            let p := unpairNat payload
            match decodeFormFuel fuel p.1, decodeFormFuel fuel p.2 with
            | some φ, some ψ => some (.imp φ ψ)
            | _, _ => none
        | 4 =>
            let p := unpairNat payload
            match decodeFormFuel fuel p.1, decodeFormFuel fuel p.2 with
            | some φ, some ψ => some (.and φ ψ)
            | _, _ => none
        | 5 =>
            let p := unpairNat payload
            match decodeFormFuel fuel p.1, decodeFormFuel fuel p.2 with
            | some φ, some ψ => some (.or φ ψ)
            | _, _ => none
        | 6 => (decodeFormFuel fuel payload).map .all
        | _ => none

/-- Total computable left-inverse of `encodeForm`. -/
def decodeForm (n : Nat) : Option FormT := decodeFormFuel (n + 1) n

/-- Computable Gödel diagonalization function: `⌜φ(v₀)⌝ ↦ ⌜φ(⌜φ(v₀)⌝̄)⌝`. -/
def diagFn (n : Nat) : Nat :=
  match decodeForm n with
  | some φ => encodeForm (substForm 0 (numeral n) φ)
  | none => 0

/-- A first-order structure for the arithmetical language `L`. -/
structure Model where
  Dom : Type
  zeroI : Dom
  succI : Dom → Dom
  addI : Dom → Dom → Dom
  mulI : Dom → Dom → Dom
  diagI : Dom → Dom

/-- The standard model `ℕ` of arithmetic with `diag` interpreted as `diagFn`. -/
abbrev stdModel : Model where
  Dom := Nat
  zeroI := 0
  succI := Nat.succ
  addI := Nat.add
  mulI := Nat.mul
  diagI := diagFn

/-- Extend a variable assignment with a new value at de Bruijn index `0`. -/
def extendEnv {α : Type} (ρ : Nat → α) (a : α) : Nat → α
  | 0 => a
  | i + 1 => ρ i

/-- Evaluation of an `ArithTerm` in a model `M` under assignment `ρ`. -/
def evalTerm (M : Model) (ρ : Nat → M.Dom) : ArithTerm → M.Dom
  | .var i => ρ i
  | .zero => M.zeroI
  | .succ t => M.succI (evalTerm M ρ t)
  | .add t u => M.addI (evalTerm M ρ t) (evalTerm M ρ u)
  | .mul t u => M.mulI (evalTerm M ρ t) (evalTerm M ρ u)
  | .diag t => M.diagI (evalTerm M ρ t)

/-- Evaluation of a closed term in `stdModel`. -/
def evalStd (t : ArithTerm) : Nat := evalTerm stdModel (fun _ => 0) t

/-- Tarski satisfaction of `FormT` in `(M, Tr)` under assignment `ρ`. -/
def SatT (M : Model) (Tr : M.Dom → Prop) (ρ : Nat → M.Dom) : FormT → Prop
  | .eq t u => evalTerm M ρ t = evalTerm M ρ u
  | .truth t => Tr (evalTerm M ρ t)
  | .bot => False
  | .imp φ ψ => SatT M Tr ρ φ → SatT M Tr ρ ψ
  | .and φ ψ => SatT M Tr ρ φ ∧ SatT M Tr ρ ψ
  | .or φ ψ => SatT M Tr ρ φ ∨ SatT M Tr ρ ψ
  | .all φ => ∀ a : M.Dom, SatT M Tr (extendEnv ρ a) φ

/-- Satisfaction of base-language formulas in `M`. -/
def SatBase (M : Model) (ρ : Nat → M.Dom) (φ : FormT) : Prop :=
  SatT M (fun _ => False) ρ φ

/-- A model has distinct numerals if distinct natural numbers denote distinct elements. -/
def DistinctNumerals (M : Model) : Prop :=
  ∀ m n : Nat, evalTerm M (fun _ => M.zeroI) (numeral m) = evalTerm M (fun _ => M.zeroI) (numeral n) → m = n

/-- Semantic consequence over expanded models `(M, Tr)` with distinct numerals. -/
def SemConseqArithT (Γ : FormT → Prop) (φ : FormT) : Prop :=
  ∀ (M : Model) (Tr : M.Dom → Prop),
    DistinctNumerals M →
    (∀ ψ, Γ ψ → SatT M Tr (fun _ => M.zeroI) ψ) →
    SatT M Tr (fun _ => M.zeroI) φ

/-- Semantic consequence over base models `M` with distinct numerals. -/
def SemConseqArithBase (Γ : FormT → Prop) (φ : FormT) : Prop :=
  ∀ (M : Model),
    DistinctNumerals M →
    (∀ ψ, Γ ψ → SatBase M (fun _ => M.zeroI) ψ) →
    SatBase M (fun _ => M.zeroI) φ

/-- Classical Hilbert deduction system for `FormT` sentences and formulas. -/
inductive ProvT (Γ : FormT → Prop) : FormT → Prop where
  | ax (φ : FormT) : Γ φ → ProvT Γ φ
  | k (φ ψ : FormT) : ProvT Γ (.imp φ (.imp ψ φ))
  | s (φ ψ χ : FormT) : ProvT Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | dne (φ : FormT) : ProvT Γ (.imp (neg (neg φ)) φ)
  | andIntro (φ ψ : FormT) : ProvT Γ (.imp φ (.imp ψ (.and φ ψ)))
  | andElimL (φ ψ : FormT) : ProvT Γ (.imp (.and φ ψ) φ)
  | andElimR (φ ψ : FormT) : ProvT Γ (.imp (.and φ ψ) ψ)
  | orIntroL (φ ψ : FormT) : ProvT Γ (.imp φ (.or φ ψ))
  | orIntroR (φ ψ : FormT) : ProvT Γ (.imp ψ (.or φ ψ))
  | orElim (φ ψ χ : FormT) : ProvT Γ (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | eqRefl (t : ArithTerm) : ProvT Γ (.eq t t)
  | eqSymm (t u : ArithTerm) : ProvT Γ (.imp (.eq t u) (.eq u t))
  | eqSubstTruth (t u : ArithTerm) : ProvT Γ (.imp (.eq t u) (.imp (.truth t) (.truth u)))
  | allElim (φ : FormT) (t : ArithTerm) : TermClosedAt 0 t → ProvT Γ (.imp (.all φ) (substForm 0 t φ))
  | mp (φ ψ : FormT) : ProvT Γ (.imp φ ψ) → ProvT Γ φ → ProvT Γ ψ

/-- Deflationary Tarski biconditionals (`TB`) for all base-language sentences. -/
def TBSchema (χ : FormT) : Prop :=
  ∃ φ : FormT, IsBaseForm φ ∧ IsSentence φ ∧ χ = iffF (.truth (numeral (encodeForm φ))) φ

/-- Compositional truth without induction (`CT⁻`): `TB` plus compositional clauses for base sentences. -/
def CTMinusAxioms (χ : FormT) : Prop :=
  TBSchema χ
  ∨ χ = neg (.truth (numeral (encodeForm .bot)))
  ∨ (∃ φ ψ : FormT, IsBaseForm φ ∧ IsSentence φ ∧ IsBaseForm ψ ∧ IsSentence ψ ∧
      χ = iffF (.truth (numeral (encodeForm (.and φ ψ))))
               (.and (.truth (numeral (encodeForm φ))) (.truth (numeral (encodeForm ψ)))))
  ∨ (∃ φ ψ : FormT, IsBaseForm φ ∧ IsSentence φ ∧ IsBaseForm ψ ∧ IsSentence ψ ∧
      χ = iffF (.truth (numeral (encodeForm (.or φ ψ))))
               (.or (.truth (numeral (encodeForm φ))) (.truth (numeral (encodeForm ψ)))))
  ∨ (∃ φ ψ : FormT, IsBaseForm φ ∧ IsSentence φ ∧ IsBaseForm ψ ∧ IsSentence ψ ∧
      χ = iffF (.truth (numeral (encodeForm (.imp φ ψ))))
               (.imp (.truth (numeral (encodeForm φ))) (.truth (numeral (encodeForm ψ)))))

/-- Unrestricted self-applicable Tarski biconditionals over ALL `FormT` sentences. -/
def FullTBSchema (χ : FormT) : Prop :=
  ∃ φ : FormT, IsSentence φ ∧ χ = iffF (.truth (numeral (encodeForm φ))) φ

/-- The canonical Liar template `¬ True(diag(v₀))` and Liar sentence `λ`. -/
def liarTemplate : FormT := neg (.truth (.diag (.var 0)))

/-- The explicit self-referential Liar sentence `¬ True(diag(⌜liarTemplate⌝̄))`. -/
def liarSent : FormT := substForm 0 (numeral (encodeForm liarTemplate)) liarTemplate

/-- The true diagonal identity for `liarSent`: `diag(⌜liarTemplate⌝̄) = ⌜liarSent⌝̄`. -/
def liarDiagEq : FormT := .eq (.diag (numeral (encodeForm liarTemplate))) (numeral (encodeForm liarSent))

/-- A concrete consistent incomplete base theory: successor axioms ensuring distinct numerals. -/
def BaseArith (φ : FormT) : Prop :=
  φ = .all (neg (.eq (.succ (.var 0)) .zero))
  ∨ φ = .all (.all (.imp (.eq (.succ (.var 0)) (.succ (.var 1))) (.eq (.var 0) (.var 1))))

/-- Concrete base sentence `0 + 0 = 0`, independent of `BaseArith`. -/
def zeroAddZero : FormT := .eq (.add .zero .zero) .zero

/-- Provability-as-truth predicate `True_Γ(n) := ∃ φ, IsSentence φ ∧ ⌜φ⌝ = n ∧ Γ ⊢ φ`. -/
def ProvTruth (Γ : FormT → Prop) (n : Nat) : Prop :=
  ∃ φ : FormT, IsSentence φ ∧ encodeForm φ = n ∧ ProvT Γ φ

/- Kripke's Strong Kleene (`K₃`) minimal fixed point `(KripkeTrue, KripkeFalse)` on `FormT`. -/
mutual
  inductive KripkeTrue : FormT → Prop where
    | eq_t (t u : ArithTerm) : evalStd t = evalStd u → KripkeTrue (.eq t u)
    | truth_t (t : ArithTerm) (φ : FormT) :
        IsSentence φ → encodeForm φ = evalStd t → KripkeTrue φ → KripkeTrue (.truth t)
    | and_t (φ ψ : FormT) : KripkeTrue φ → KripkeTrue ψ → KripkeTrue (.and φ ψ)
    | or_tl (φ ψ : FormT) : KripkeTrue φ → KripkeTrue (.or φ ψ)
    | or_tr (φ ψ : FormT) : KripkeTrue ψ → KripkeTrue (.or φ ψ)
    | imp_tl (φ ψ : FormT) : KripkeFalse φ → KripkeTrue (.imp φ ψ)
    | imp_tr (φ ψ : FormT) : KripkeTrue ψ → KripkeTrue (.imp φ ψ)
    | all_t (φ : FormT) :
        (∀ n : Nat, KripkeTrue (substForm 0 (numeral n) φ)) → KripkeTrue (.all φ)

  inductive KripkeFalse : FormT → Prop where
    | eq_f (t u : ArithTerm) : evalStd t ≠ evalStd u → KripkeFalse (.eq t u)
    | bot_f : KripkeFalse .bot
    | truth_f_noncode (t : ArithTerm) :
        (∀ φ : FormT, IsSentence φ → encodeForm φ ≠ evalStd t) → KripkeFalse (.truth t)
    | truth_f (t : ArithTerm) (φ : FormT) :
        IsSentence φ → encodeForm φ = evalStd t → KripkeFalse φ → KripkeFalse (.truth t)
    | and_fl (φ ψ : FormT) : KripkeFalse φ → KripkeFalse (.and φ ψ)
    | and_fr (φ ψ : FormT) : KripkeFalse ψ → KripkeFalse (.and φ ψ)
    | or_f (φ ψ : FormT) : KripkeFalse φ → KripkeFalse ψ → KripkeFalse (.or φ ψ)
    | imp_f (φ ψ : FormT) : KripkeTrue φ → KripkeFalse ψ → KripkeFalse (.imp φ ψ)
    | all_f (φ : FormT) (n : Nat) :
        KripkeFalse (substForm 0 (numeral n) φ) → KripkeFalse (.all φ)
end

/-- Main theorem covering the five core mathematical pillars of theories of truth (`mo-388610`). -/
theorem main :
    -- 1. Injective Gödel coding and constructive Diagonal Lemma in `stdModel`
    (∀ φ : FormT, decodeForm (encodeForm φ) = some φ)
    ∧ (∀ (ψ : FormT), ClosedAt 1 ψ →
        ∃ γ : FormT, IsSentence γ ∧ (IsBaseForm ψ → IsBaseForm γ) ∧
          ∀ Tr : Nat → Prop,
            SatT stdModel Tr (fun _ => 0) γ ↔
            SatT stdModel Tr (fun _ => 0) (substForm 0 (numeral (encodeForm γ)) ψ))
    -- 2. Tarski's Undefinability of Truth and syntactic inconsistency of unrestricted `FullTBSchema`
    ∧ (¬ ∃ τ : FormT, IsBaseForm τ ∧ ClosedAt 1 τ ∧
          ∀ φ : FormT, IsBaseForm φ → IsSentence φ →
            (SatBase stdModel (fun _ => 0) (substForm 0 (numeral (encodeForm φ)) τ) ↔
             SatBase stdModel (fun _ => 0) φ))
    ∧ ProvT (fun χ => FullTBSchema χ ∨ χ = liarDiagEq) .bot
    -- 3. Soundness, semantic conservativity of `CT⁻`, and consistency from global reflection
    ∧ (∀ (Γ : FormT → Prop) (φ : FormT), ProvT Γ φ → SemConseqArithT Γ φ)
    ∧ (∀ (Γ : FormT → Prop), (∀ ψ, Γ ψ → IsBaseForm ψ) →
        ∀ φ : FormT, IsBaseForm φ → IsSentence φ →
          (SemConseqArithT (fun χ => Γ χ ∨ CTMinusAxioms χ) φ ↔ SemConseqArithBase Γ φ))
    ∧ (∀ (Γ : FormT → Prop) (M : Model) (Tr : M.Dom → Prop),
        (∀ φ : FormT, ProvT Γ φ → Tr (evalTerm M (fun _ => M.zeroI) (numeral (encodeForm φ)))) →
        ¬ Tr (evalTerm M (fun _ => M.zeroI) (numeral (encodeForm .bot))) →
        ¬ ProvT Γ .bot)
    -- 4. Provability-as-truth `True_T(⌜φ⌝) := Γ ⊢ φ`: conjunction, consistency, and failure of negation-completeness
    ∧ (∀ (Γ : FormT → Prop) (φ ψ : FormT), IsSentence φ → IsSentence ψ →
        (ProvTruth Γ (encodeForm (.and φ ψ)) ↔
         ProvTruth Γ (encodeForm φ) ∧ ProvTruth Γ (encodeForm ψ)))
    ∧ (∀ (Γ : FormT → Prop), ¬ ProvT Γ .bot →
        ∀ φ : FormT, IsSentence φ →
          ProvTruth Γ (encodeForm (neg φ)) → ¬ ProvTruth Γ (encodeForm φ))
    ∧ (¬ ProvT BaseArith .bot
        ∧ IsSentence zeroAddZero
        ∧ ¬ ProvTruth BaseArith (encodeForm zeroAddZero)
        ∧ ¬ ProvTruth BaseArith (encodeForm (neg zeroAddZero))
        ∧ ProvTruth BaseArith (encodeForm (.or zeroAddZero (neg zeroAddZero))))
    -- 5. Kripke's Strong Kleene (`K₃`) minimal fixed point: consistency, transparency, classical agreement, and Liar gap
    ∧ (∀ φ : FormT, ¬ (KripkeTrue φ ∧ KripkeFalse φ))
    ∧ (∀ φ : FormT, IsSentence φ →
        (KripkeTrue (.truth (numeral (encodeForm φ))) ↔ KripkeTrue φ) ∧
        (KripkeFalse (.truth (numeral (encodeForm φ))) ↔ KripkeFalse φ))
    ∧ (∀ φ : FormT, IsBaseForm φ → IsSentence φ →
        (KripkeTrue φ ↔ SatBase stdModel (fun _ => 0) φ) ∧
        (KripkeFalse φ ↔ ¬ SatBase stdModel (fun _ => 0) φ))
    ∧ (IsSentence liarSent ∧ ¬ KripkeTrue liarSent ∧ ¬ KripkeFalse liarSent ∧ ¬ KripkeTrue (neg liarSent)) := by
  sorry

end OMA.S_mo_388610
