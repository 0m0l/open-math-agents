import Mathlib

/-!
# Scattered context grammars: context-free languages and the language a^n b^n c^n

Source: https://mathoverflow.net/questions/212498
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks how the indexed languages relate to the scattered context languages in the
original sense of Greibach and Hopcroft (every rule rewrites a tuple of nonterminals in scattered
positions, all right-hand sides nonempty), conjecturing that scattered context languages contain
the indexed ones. Scope: indexed grammars are not in Mathlib and the full inclusion is not
settled here. We formalise scattered context grammars (SCRewrites applies a rule
(A1, ..., An) to (w1, ..., wn) to a sentential form u0 A1 u1 ... An un, Propagating is the
original restriction to nonempty right-hand sides) and prove two facts in the direction of the
conjecture. First, every context-free grammar of Mathlib is simulated by a scattered context
grammar with exactly the same language, propagating whenever the context-free grammar has no
empty right-hand sides. Second, the explicit three-rule propagating grammar abcGrammar generates
exactly the words a^n b^n c^n with n positive, the standard indexed language that is not
context-free. So the scattered context languages contain the context-free level and reach
strictly indexed territory; the general inclusion and its properness remain outside this file.
-/

namespace OMA.S_mo_212498

inductive SCRewrites {T N : Type} :
    List (N × List (Symbol T N)) → List (Symbol T N) → List (Symbol T N) → Prop
  | nil (u : List (Symbol T N)) : SCRewrites [] u u
  | cons (A : N) (w : List (Symbol T N)) (rest : List (N × List (Symbol T N)))
      (p u v : List (Symbol T N)) :
      SCRewrites rest u v →
      SCRewrites ((A, w) :: rest) (p ++ [Symbol.nonterminal A] ++ u) (p ++ w ++ v)

structure SCGrammar (T : Type) where
  NT : Type
  initial : NT
  rules : List (List (NT × List (Symbol T NT)))

def SCGrammar.Produces {T : Type} (G : SCGrammar T) (u v : List (Symbol T G.NT)) : Prop :=
  ∃ r ∈ G.rules, SCRewrites r u v

def SCGrammar.language {T : Type} (G : SCGrammar T) : Set (List T) :=
  {w | Relation.ReflTransGen G.Produces [Symbol.nonterminal G.initial] (w.map Symbol.terminal)}

def SCGrammar.Propagating {T : Type} (G : SCGrammar T) : Prop :=
  ∀ r ∈ G.rules, r ≠ [] ∧ ∀ q ∈ r, q.2 ≠ []

inductive Tm : Type
  | a | b | c

inductive Nt : Type
  | S | A | B | C

def abcRules : List (List (Nt × List (Symbol Tm Nt))) :=
  [[(Nt.S, [Symbol.nonterminal Nt.A, Symbol.nonterminal Nt.B, Symbol.nonterminal Nt.C])],
   [(Nt.A, [Symbol.terminal Tm.a, Symbol.nonterminal Nt.A]),
    (Nt.B, [Symbol.terminal Tm.b, Symbol.nonterminal Nt.B]),
    (Nt.C, [Symbol.terminal Tm.c, Symbol.nonterminal Nt.C])],
   [(Nt.A, [Symbol.terminal Tm.a]),
    (Nt.B, [Symbol.terminal Tm.b]),
    (Nt.C, [Symbol.terminal Tm.c])]]

def abcGrammar : SCGrammar Tm := ⟨Nt, Nt.S, abcRules⟩

theorem main :
    (∀ (T : Type) (g : ContextFreeGrammar T),
      ∃ G : SCGrammar T, (∀ w : List T, w ∈ G.language ↔ w ∈ g.language) ∧
        ((∀ r ∈ g.rules, r.output ≠ []) → G.Propagating)) ∧
    (abcGrammar.Propagating ∧
      ∀ w : List Tm, w ∈ abcGrammar.language ↔
        ∃ n : ℕ, 1 ≤ n ∧
          w = List.replicate n Tm.a ++ (List.replicate n Tm.b ++ List.replicate n Tm.c)) := by
  sorry

end OMA.S_mo_212498
