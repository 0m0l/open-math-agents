import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_510179

/-!
# Formalization of MathOverflow 510179
Polarity-based translation of second-order classical logic ($\mathbf{LK}^2$) into second-order
linear logic ($\mathbf{LL}^2$), resolving the second-order existential obstruction for
$\exists X\,(0 \in X \lor 1 \in X)$:
1. Soundness of full $\mathbf{LL}^2$ (with Cut, exponentials, and second-order quantifiers) in the
   4-element Girard quantale `Q4`, proving that the naive additive translation $?(!Q \oplus !Q^\bot)$
   and $?(!Q \oplus !!Q^\bot)$ are unprovable in $\mathbf{LL}^2$.
2. Girard's economical polarity-based translation `lkToLL : LKForm → LLForm` sending every
   classical formula to a negative `?`-coalgebra (`LLProof [.bang (lkToLL A).dual, lkToLL A]`),
   commuting with second-order substitution up to linear equivalence, and validating classical
   double-negation elimination.
3. Full soundness of `lkToLL` from second-order classical logic $\mathbf{LK}^2$ into $\mathbf{LL}^2$.
4. Exact resolution of $\exists X\,(0 \in X \lor 1 \in X)$ with the question's witness
   $P(0) = Q, P(1) = \neg Q$ in both $\mathbf{LK}^2$ and $\mathbf{LL}^2$.
-/

/-! ### 1. Second-Order Linear Logic ($\mathbf{LL}^2$) -/

/-- Second-order linear logic formulas in de Bruijn representation, where each second-order
predicate variable `n` is applied to a boolean argument `b` (`false` for `0 ∈ X`, `true` for `1 ∈ X`). -/
inductive LLForm where
  | var : Nat → Bool → LLForm
  | nvar : Nat → Bool → LLForm
  | one : LLForm
  | bot : LLForm
  | top : LLForm
  | zero : LLForm
  | tens : LLForm → LLForm → LLForm
  | par : LLForm → LLForm → LLForm
  | withF : LLForm → LLForm → LLForm
  | plus : LLForm → LLForm → LLForm
  | bang : LLForm → LLForm
  | whynot : LLForm → LLForm
  | all : LLForm → LLForm
  | ex : LLForm → LLForm
deriving DecidableEq

/-- Involutive linear negation (De Morgan duality) on $\mathbf{LL}^2$ formulas. -/
def LLForm.dual : LLForm → LLForm
  | .var n b => .nvar n b
  | .nvar n b => .var n b
  | .one => .bot
  | .bot => .one
  | .top => .zero
  | .zero => .top
  | .tens A B => .par A.dual B.dual
  | .par A B => .tens A.dual B.dual
  | .withF A B => .plus A.dual B.dual
  | .plus A B => .withF A.dual B.dual
  | .bang A => .whynot A.dual
  | .whynot A => .bang A.dual
  | .all A => .ex A.dual
  | .ex A => .all A.dual

/-- Shift free second-order de Bruijn indices `≥ c` upward by `d`. -/
def llLift (c d : Nat) : LLForm → LLForm
  | .var n b => if n < c then .var n b else .var (n + d) b
  | .nvar n b => if n < c then .nvar n b else .nvar (n + d) b
  | .one => .one
  | .bot => .bot
  | .top => .top
  | .zero => .zero
  | .tens A B => .tens (llLift c d A) (llLift c d B)
  | .par A B => .par (llLift c d A) (llLift c d B)
  | .withF A B => .withF (llLift c d A) (llLift c d B)
  | .plus A B => .plus (llLift c d A) (llLift c d B)
  | .bang A => .bang (llLift c d A)
  | .whynot A => .whynot (llLift c d A)
  | .all A => .all (llLift (c + 1) d A)
  | .ex A => .ex (llLift (c + 1) d A)

/-- Capture-avoiding second-order predicate substitution `A[P / k]` in $\mathbf{LL}^2$. -/
def llSubst (k : Nat) (P : Bool → LLForm) : LLForm → LLForm
  | .var n b =>
      if n < k then .var n b
      else if n = k then P b
      else .var (n - 1) b
  | .nvar n b =>
      if n < k then .nvar n b
      else if n = k then (P b).dual
      else .nvar (n - 1) b
  | .one => .one
  | .bot => .bot
  | .top => .top
  | .zero => .zero
  | .tens A B => .tens (llSubst k P A) (llSubst k P B)
  | .par A B => .par (llSubst k P A) (llSubst k P B)
  | .withF A B => .withF (llSubst k P A) (llSubst k P B)
  | .plus A B => .plus (llSubst k P A) (llSubst k P B)
  | .bang A => .bang (llSubst k P A)
  | .whynot A => .whynot (llSubst k P A)
  | .all A => .all (llSubst (k + 1) (fun b => llLift 0 1 (P b)) A)
  | .ex A => .ex (llSubst (k + 1) (fun b => llLift 0 1 (P b)) A)

/-- Predicate stating that every formula in a sequent is a `?`-formula (exponential context). -/
def AllWhynot : List LLForm → Prop
  | [] => True
  | .whynot _ :: Γ => AllWhynot Γ
  | _ :: _ => False

/-- One-sided sequent calculus for full second-order linear logic $\mathbf{LL}^2$ (with Cut). -/
inductive LLProof : List LLForm → Prop where
  | ax (A : LLForm) : LLProof [A, A.dual]
  | exch {Γ₁ Γ₂ : List LLForm} {A B : LLForm} :
      LLProof (Γ₁ ++ A :: B :: Γ₂) → LLProof (Γ₁ ++ B :: A :: Γ₂)
  | one : LLProof [.one]
  | bot {Γ : List LLForm} : LLProof Γ → LLProof (.bot :: Γ)
  | top (Γ : List LLForm) : LLProof (.top :: Γ)
  | tens {Γ Δ : List LLForm} {A B : LLForm} :
      LLProof (A :: Γ) → LLProof (B :: Δ) → LLProof (.tens A B :: (Γ ++ Δ))
  | par {Γ : List LLForm} {A B : LLForm} :
      LLProof (A :: B :: Γ) → LLProof (.par A B :: Γ)
  | withR {Γ : List LLForm} {A B : LLForm} :
      LLProof (A :: Γ) → LLProof (B :: Γ) → LLProof (.withF A B :: Γ)
  | plusL {Γ : List LLForm} {A B : LLForm} :
      LLProof (A :: Γ) → LLProof (.plus A B :: Γ)
  | plusR {Γ : List LLForm} {A B : LLForm} :
      LLProof (B :: Γ) → LLProof (.plus A B :: Γ)
  | bang {Γ : List LLForm} {A : LLForm} :
      AllWhynot Γ → LLProof (A :: Γ) → LLProof (.bang A :: Γ)
  | wk {Γ : List LLForm} (A : LLForm) :
      LLProof Γ → LLProof (.whynot A :: Γ)
  | contr {Γ : List LLForm} {A : LLForm} :
      LLProof (.whynot A :: .whynot A :: Γ) → LLProof (.whynot A :: Γ)
  | derel {Γ : List LLForm} {A : LLForm} :
      LLProof (A :: Γ) → LLProof (.whynot A :: Γ)
  | all {Γ : List LLForm} {A : LLForm} :
      LLProof (A :: Γ.map (llLift 0 1)) → LLProof (.all A :: Γ)
  | ex {Γ : List LLForm} {A : LLForm} (P : Bool → LLForm) :
      LLProof (llSubst 0 P A :: Γ) → LLProof (.ex A :: Γ)
  | cut {Γ Δ : List LLForm} (A : LLForm) :
      LLProof (A :: Γ) → LLProof (A.dual :: Δ) → LLProof (Γ ++ Δ)

/-! ### 2. 4-Element Girard Quantale Semantics (`Q4`) for $\mathbf{LL}^2$ -/

/-- The 4-element Boolean Girard quantale $Q_4 = \mathbb{B} \times \mathbb{B}$. -/
abbrev Q4 := Bool × Bool

def q4Dual (x : Q4) : Q4 := (!x.1, !x.2)
def q4And (x y : Q4) : Q4 := (x.1 && y.1, x.2 && y.2)
def q4Or (x y : Q4) : Q4 := (x.1 || y.1, x.2 || y.2)
def q4Bang (x : Q4) : Q4 := (x.1 && x.2, x.1 && x.2)
def q4Whynot (x : Q4) : Q4 := (x.1 || x.2, x.1 || x.2)

/-- All 4 elements of `Q4`. -/
def allQ4 : List Q4 := [(false, false), (false, true), (true, false), (true, true)]

/-- All 16 unary predicates `Bool → Q4` over `{0, 1}`. -/
def allPred4 : List (Bool → Q4) :=
  allQ4.flatMap (fun x0 => allQ4.map (fun x1 b => if b then x1 else x0))

/-- Extend a second-order valuation `ρ` by binding variable `0` to `x`. -/
def envCons (x : Bool → Q4) (ρ : Nat → Bool → Q4) : Nat → Bool → Q4
  | 0 => x
  | n + 1 => ρ n

/-- Denotational interpretation of $\mathbf{LL}^2$ formulas in `Q4`. -/
def evalLL (ρ : Nat → Bool → Q4) : LLForm → Q4
  | .var n b => ρ n b
  | .nvar n b => q4Dual (ρ n b)
  | .one => (true, true)
  | .bot => (false, false)
  | .top => (true, true)
  | .zero => (false, false)
  | .tens A B => q4And (evalLL ρ A) (evalLL ρ B)
  | .par A B => q4Or (evalLL ρ A) (evalLL ρ B)
  | .withF A B => q4And (evalLL ρ A) (evalLL ρ B)
  | .plus A B => q4Or (evalLL ρ A) (evalLL ρ B)
  | .bang A => q4Bang (evalLL ρ A)
  | .whynot A => q4Whynot (evalLL ρ A)
  | .all A => allPred4.foldr (fun x acc => q4And (evalLL (envCons x ρ) A) acc) (true, true)
  | .ex A => allPred4.foldr (fun x acc => q4Or (evalLL (envCons x ρ) A) acc) (false, false)

/-- Denotational interpretation of an $\mathbf{LL}^2$ sequent (disjunction via `q4Or`). -/
def evalSeq (ρ : Nat → Bool → Q4) : List LLForm → Q4
  | [] => (false, false)
  | A :: Γ => q4Or (evalLL ρ A) (evalSeq ρ Γ)

/-! ### 3. Second-Order Classical Logic ($\mathbf{LK}^2$) and Polarity-Based Translation -/

/-- Formulas of second-order classical logic $\mathbf{LK}^2$ (implicational + $\bot$ + $\forall$,
functionally complete for $\neg, \lor, \land, \exists$). -/
inductive LKForm where
  | var : Nat → Bool → LKForm
  | bot : LKForm
  | imp : LKForm → LKForm → LKForm
  | all : LKForm → LKForm
deriving DecidableEq

/-- Classical negation $\neg A := A \to \bot$. -/
def lkNot (A : LKForm) : LKForm := .imp A .bot

/-- Classical disjunction $A \lor B := (A \to \bot) \to B$. -/
def lkOr (A B : LKForm) : LKForm := .imp (lkNot A) B

/-- Classical second-order existential $\exists X.\, A := \neg \forall X.\, \neg A$. -/
def lkEx (A : LKForm) : LKForm := lkNot (.all (lkNot A))

/-- Classical double-negation elimination schema $((A \to \bot) \to \bot) \to A$. -/
def lkDNE (A : LKForm) : LKForm := .imp (lkNot (lkNot A)) A

/-- Shift free second-order indices `≥ c` upward by `d` in $\mathbf{LK}^2$. -/
def lkLift (c d : Nat) : LKForm → LKForm
  | .var n b => if n < c then .var n b else .var (n + d) b
  | .bot => .bot
  | .imp A B => .imp (lkLift c d A) (lkLift c d B)
  | .all A => .all (lkLift (c + 1) d A)

/-- Capture-avoiding second-order predicate substitution `A[P / k]` in $\mathbf{LK}^2$. -/
def lkSubst (k : Nat) (P : Bool → LKForm) : LKForm → LKForm
  | .var n b =>
      if n < k then .var n b
      else if n = k then P b
      else .var (n - 1) b
  | .bot => .bot
  | .imp A B => .imp (lkSubst k P A) (lkSubst k P B)
  | .all A => .all (lkSubst (k + 1) (fun b => lkLift 0 1 (P b)) A)

/-- Natural-deduction / intuitionistic-plus-DNE proof system for full $\mathbf{LK}^2$. -/
inductive LKProof : List LKForm → LKForm → Prop where
  | ax {Γ : List LKForm} {A : LKForm} : A ∈ Γ → LKProof Γ A
  | impI {Γ : List LKForm} {A B : LKForm} : LKProof (A :: Γ) B → LKProof Γ (.imp A B)
  | impE {Γ : List LKForm} {A B : LKForm} :
      LKProof Γ (.imp A B) → LKProof Γ A → LKProof Γ B
  | dne {Γ : List LKForm} (A : LKForm) :
      LKProof (lkNot A :: Γ) .bot → LKProof Γ A
  | allI {Γ : List LKForm} {A : LKForm} :
      LKProof (Γ.map (lkLift 0 1)) A → LKProof Γ (.all A)
  | allE {Γ : List LKForm} {A : LKForm} (P : Bool → LKForm) :
      LKProof Γ (.all A) → LKProof Γ (lkSubst 0 P A)

/-- Girard's economical polarity-based (negative / call-by-name) translation $\mathbf{LK}^2 \to \mathbf{LL}^2$:
atoms are shifted negatively via `?`, $\bot$ maps to $\bot$, $A \to B$ maps to $(!A^\circ) \multimap B^\circ
= ?((A^\circ)^\bot) \wp B^\circ$, and $\forall X$ requires zero exponentials. -/
def lkToLL : LKForm → LLForm
  | .var n b => .whynot (.var n b)
  | .bot => .bot
  | .imp A B => .par (.whynot (lkToLL A).dual) (lkToLL B)
  | .all A => .all (lkToLL A)

/-- The question's second-order formula $\exists X\,(0 \in X \lor 1 \in X)$ in $\mathbf{LK}^2$. -/
def exExample : LKForm :=
  lkEx (lkOr (.var 0 false) (.var 0 true))

/-- The question's witness predicate $P(0) = Q, P(1) = \neg Q$ (with $Q := \text{var } 0\ \text{false}$). -/
def witnessP : Bool → LKForm
  | false => .var 0 false
  | true => lkNot (.var 0 false)

/-! ### 4. Main Theorem Statement -/

theorem main :
    -- Part 1: Soundness of LL² in Q4 and unprovability of the naive additive translation
    ((∀ (Γ : List LLForm), LLProof Γ → ∀ (ρ : Nat → Bool → Q4), evalSeq ρ Γ = (true, true)) ∧
     ¬ LLProof [.plus (.bang (.var 0 false)) (.bang (.nvar 0 false))] ∧
     ¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.nvar 0 false)))] ∧
     ¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.bang (.nvar 0 false))))]) ∧
    -- Part 2: Negative coalgebra structure, substitution equivalence, and DNE in LL²
    ((∀ A : LKForm, LLProof [.bang (lkToLL A).dual, lkToLL A]) ∧
     (∀ (k : Nat) (P : Bool → LKForm) (A : LKForm),
        LLProof [(llSubst k (fun b => lkToLL (P b)) (lkToLL A)).dual, lkToLL (lkSubst k P A)] ∧
        LLProof [(lkToLL (lkSubst k P A)).dual, llSubst k (fun b => lkToLL (P b)) (lkToLL A)]) ∧
     (∀ A : LKForm, LLProof [lkToLL (lkDNE A)])) ∧
    -- Part 3: Full soundness of the polarity-based translation LK² → LL²
    (∀ (Γ : List LKForm) (A : LKForm),
       LKProof Γ A → LLProof (lkToLL A :: Γ.map (fun B => .whynot (lkToLL B).dual))) ∧
    -- Part 4: Exact resolution of ∃X (0 ∈ X ∨ 1 ∈ X) in LK² and LL²
    (LKProof [] (lkOr (witnessP false) (witnessP true)) ∧
     LKProof [] exExample ∧
     LLProof [lkToLL exExample] ∧
     LLProof [.bang (.par (.whynot (.var 0 false)) (.whynot (.bang (.nvar 0 false))))] ∧
     LLProof [.whynot (.ex (.bang (.par (.whynot (.var 0 false)) (.whynot (.var 0 true)))))]) := by
  sorry

end OMA.S_mo_510179
