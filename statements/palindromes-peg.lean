import Mathlib

/-!
# Is there a parsing expression grammar for palindromes?

Source: https://arxiv.org/abs/2608.29592
Credit: @sbkoth

Following Definitions 2.3–2.5 of Kim and Park (arXiv:2608.29592), a parsing expression grammar
(PEG) over a terminal alphabet `T` has a finite set of nonterminals `Fin numNonterms`, a start
nonterminal `start`, and a rule function assigning a parsing expression to each nonterminal.
Parsing expressions are built from `ε` (`eps`), `fail`, terminals, nonterminals, sequence,
prioritized choice (`e₁ / e₂`), and negative lookahead (`!e`). Positive lookahead `&e := !(!e)`,
wildcard `.` (`term false / term true`), EOF `!.`, and Kleene star `e*` (a fresh nonterminal
`A ← e A / ε` when `e` always consumes at least one symbol) are standard abbreviations.

Big-step semantics `Eval rules e w r` relates an expression and input word to `some rem`
(success leaving suffix `rem`) or `none` (failure). A PEG is `IsTotal` when every expression
terminates on every input word, and `Accepts` a word under the full-consumption convention
(Def. 2.5) when starting from `start` succeeds leaving the empty suffix `[]`.

The binary alphabet `{a, b}` is modeled by `Bool`. The theorem asks whether there exists a
total PEG recognizing the set of even-length binary palindromes (a proof of either the theorem
or its negation resolves the problem).
-/

namespace OMA.S_palindromes_peg

/-- Parsing expressions over nonterminal type `N` and terminal alphabet `T`
(Def. 2.3 of arXiv:2608.29592). -/
inductive PExpr (N T : Type) : Type
  | eps : PExpr N T
  | fail : PExpr N T
  | term : T → PExpr N T
  | nonterm : N → PExpr N T
  | seq : PExpr N T → PExpr N T → PExpr N T
  | choice : PExpr N T → PExpr N T → PExpr N T
  | not : PExpr N T → PExpr N T

/-- A finite parsing expression grammar over terminal alphabet `T`
(Def. 2.4 of arXiv:2608.29592). -/
structure PEG (T : Type) : Type where
  /-- Number of nonterminals; the nonterminal set is `Fin numNonterms`. -/
  numNonterms : ℕ
  /-- The start nonterminal. -/
  start : Fin numNonterms
  /-- Rule mapping each nonterminal to its parsing expression. -/
  rules : Fin numNonterms → PExpr (Fin numNonterms) T

/-- Big-step deterministic recognition semantics `G ⊢ e, w ⇓ r`
(Def. 2.4 of arXiv:2608.29592). Result `some rem` denotes success leaving suffix `rem`;
`none` denotes failure. -/
inductive Eval {N T : Type} (rules : N → PExpr N T) :
    PExpr N T → List T → Option (List T) → Prop
  | eps (w : List T) :
      Eval rules .eps w (some w)
  | fail (w : List T) :
      Eval rules .fail w none
  | term_succ (a : T) (w : List T) :
      Eval rules (.term a) (a :: w) (some w)
  | term_fail_nil (a : T) :
      Eval rules (.term a) [] none
  | term_fail_cons (a b : T) (w : List T) (h : b ≠ a) :
      Eval rules (.term a) (b :: w) none
  | var (A : N) (w : List T) (r : Option (List T)) :
      Eval rules (rules A) w r →
      Eval rules (.nonterm A) w r
  | seq_succ (e₁ e₂ : PExpr N T) (w y : List T) (r : Option (List T)) :
      Eval rules e₁ w (some y) →
      Eval rules e₂ y r →
      Eval rules (.seq e₁ e₂) w r
  | seq_fail (e₁ e₂ : PExpr N T) (w : List T) :
      Eval rules e₁ w none →
      Eval rules (.seq e₁ e₂) w none
  | choice_left (e₁ e₂ : PExpr N T) (w y : List T) :
      Eval rules e₁ w (some y) →
      Eval rules (.choice e₁ e₂) w (some y)
  | choice_right (e₁ e₂ : PExpr N T) (w : List T) (r : Option (List T)) :
      Eval rules e₁ w none →
      Eval rules e₂ w r →
      Eval rules (.choice e₁ e₂) w r
  | not_succ (e : PExpr N T) (w : List T) :
      Eval rules e w none →
      Eval rules (.not e) w (some w)
  | not_fail (e : PExpr N T) (w y : List T) :
      Eval rules e w (some y) →
      Eval rules (.not e) w none

/-- A PEG is total if every parsing expression has a derivation on every input word
(Def. 2.5 of arXiv:2608.29592). -/
def IsTotal {T : Type} (G : PEG T) : Prop :=
  ∀ (e : PExpr (Fin G.numNonterms) T) (w : List T),
    ∃ r : Option (List T), Eval G.rules e w r

/-- Full-consumption acceptance: `G ⊢ S, w ⇓ ε` (Def. 2.5 of arXiv:2608.29592). -/
def Accepts {T : Type} (G : PEG T) (w : List T) : Prop :=
  Eval G.rules (.nonterm G.start) w (some [])

/-- Is there a total parsing expression grammar over `{a, b}` recognizing the set of
even-length palindromes? (A proof of either this statement or its negation resolves the
problem.) -/
theorem main :
    ∃ G : PEG Bool, IsTotal G ∧
      ∀ w : List Bool, Accepts G w ↔ (w.reverse = w ∧ Even w.length) := by
  sorry

end OMA.S_palindromes_peg
