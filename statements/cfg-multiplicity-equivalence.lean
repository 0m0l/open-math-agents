import Mathlib

/-!
# Do two grammars give every word the same number of derivations?

Source: https://arxiv.org/abs/2304.14145
Reference: N. Balaji, L. Clemente, K. Nosan, M. Shirmohammadi, and J. Worrell,
"On the Equivalence of Finitely Ambiguous Context-Free Grammars", 2023.
Credit: @sbkoth

Open problem: given two context-free grammars in which every word has finitely many leftmost
derivations, is there an algorithm that decides whether every word has the same number of
leftmost derivations in both grammars?

Conventions:
* Finite context-free grammars are encoded as tuples `EncCFG = ℕ × ℕ × ℕ × List EncRule`
  representing `(numT, numN, start, rules)`, where terminal symbols are `Sum.inl t`
  (`t < numT`) and nonterminals are `Sum.inr A` (`A < numN`). This type automatically
  inherits Mathlib's `Primcodable` instance, so `Computable f` expresses standard
  Turing/μ-recursive decidability directly.
* `ValidCFG` enforces `start < numN`, `rules.Nodup` (matching Mathlib's
  `Finset (ContextFreeRule T NT)`), and that all referenced symbols are in range.
* A leftmost derivation step rewrites the unique leftmost nonterminal (preceded only by a
  list of terminals `prefixT.map Sum.inl`) using rule index `rIdx < G.rules.length`.
  Because the leftmost nonterminal is uniquely determined at each step, a leftmost derivation
  is uniquely determined by its finite list of applied rule indices `ds : List ℕ`.
* `FiniteAmbiguity G` states that every word `w : List ℕ` has finitely many leftmost
  derivations.
* `main` asks for a total computable decider `f : EncCFG × EncCFG → Bool` that is correct
  on all pairs of valid finitely ambiguous CFGs (the promise problem). A proof of either
  `main` or its negation resolves the problem.
-/

namespace OMA.S_cfg_multiplicity_equivalence

/-- A sentential-form symbol: `Sum.inl t` is terminal `t`, `Sum.inr A` is nonterminal `A`. -/
abbrev EncSym : Type := ℕ ⊕ ℕ

/-- A production rule `(lhs, rhs)`. -/
abbrev EncRule : Type := ℕ × List EncSym

/-- Finite context-free grammar encoded as `(numT, numN, start, rules)`. -/
abbrev EncCFG : Type := ℕ × ℕ × ℕ × List EncRule

/-- Number of terminals of an encoded CFG. -/
def EncCFG.numT (G : EncCFG) : ℕ := G.1

/-- Number of nonterminals of an encoded CFG. -/
def EncCFG.numN (G : EncCFG) : ℕ := G.2.1

/-- Start nonterminal index of an encoded CFG. -/
def EncCFG.start (G : EncCFG) : ℕ := G.2.2.1

/-- List of distinct production rules of an encoded CFG. -/
def EncCFG.rules (G : EncCFG) : List EncRule := G.2.2.2

/-- Well-formedness of an encoded finite CFG: valid start symbol, no duplicate rules, and all
symbols in range. -/
def ValidCFG (G : EncCFG) : Prop :=
  G.start < G.numN ∧
  G.rules.Nodup ∧
  ∀ r ∈ G.rules,
    r.1 < G.numN ∧
    ∀ s ∈ r.2, match s with
      | Sum.inl t => t < G.numT
      | Sum.inr A => A < G.numN

/-- One leftmost derivation step applying rule `rules[rIdx]` to the first nonterminal. -/
inductive LeftmostStep (rules : List EncRule) :
    List EncSym → ℕ → List EncSym → Prop
  | apply (prefixT : List ℕ) (rIdx : ℕ) (hr : rIdx < rules.length)
      (rest : List EncSym) :
      LeftmostStep rules
        (prefixT.map Sum.inl ++ Sum.inr (rules[rIdx]).1 :: rest)
        rIdx
        (prefixT.map Sum.inl ++ (rules[rIdx]).2 ++ rest)

/-- Multi-step leftmost derivation recorded by its sequence of rule indices. -/
inductive IsLeftmostDeriv (rules : List EncRule) :
    List ℕ → List EncSym → List EncSym → Prop
  | nil (u : List EncSym) : IsLeftmostDeriv rules [] u u
  | cons (rIdx : ℕ) (ds : List ℕ) (u v z : List EncSym) :
      LeftmostStep rules u rIdx v →
      IsLeftmostDeriv rules ds v z →
      IsLeftmostDeriv rules (rIdx :: ds) u z

/-- The set of leftmost derivations of terminal word `w` in grammar `G`, indexed by their
sequences of applied rule indices. -/
def leftmostDerivs (G : EncCFG) (w : List ℕ) : Set (List ℕ) :=
  {ds : List ℕ | IsLeftmostDeriv G.rules ds [Sum.inr G.start] (w.map Sum.inl)}

/-- A grammar is finitely ambiguous if every word has finitely many leftmost derivations. -/
def FiniteAmbiguity (G : EncCFG) : Prop :=
  ∀ w : List ℕ, (leftmostDerivs G w).Finite

/-- Is there an algorithm that, given two valid finitely ambiguous context-free grammars,
decides whether every word has the same number of leftmost derivations in both? (A proof of
either this statement or its negation resolves the problem.) -/
theorem main :
    ∃ f : EncCFG × EncCFG → Bool,
      Computable f ∧
      ∀ G₁ G₂ : EncCFG,
        ValidCFG G₁ → ValidCFG G₂ →
        FiniteAmbiguity G₁ → FiniteAmbiguity G₂ →
        (f (G₁, G₂) = true ↔
          ∀ w : List ℕ, (leftmostDerivs G₁ w).ncard = (leftmostDerivs G₂ w).ncard) := by
  sorry

end OMA.S_cfg_multiplicity_equivalence
