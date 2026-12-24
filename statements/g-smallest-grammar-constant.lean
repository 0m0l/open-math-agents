import Mathlib

/-!
# Constant-factor approximation of the smallest grammar

Source: M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai and A. Shelat,
The smallest grammar problem, IEEE Trans. Inform. Theory 51 (2005); W. Rytter, Application of
Lempel–Ziv factorization to the approximation of grammar-based compression, Theoret. Comput. Sci.
302 (2003).
Problem: https://lefttosolve.com/p/g-smallest-grammar-constant
Credit: @nlhoahiep

Question, as the source states it: "Is there a polynomial-time constant-factor approximation for
the smallest context-free grammar generating a given string?"

Conventions:
* As in Charikar et al., a grammar for a string `w` is a context-free grammar whose language is
  exactly `{w}`; such a grammar is a straight-line program: its nonterminals can be numbered
  `0, …, m-1` so that the right-hand side of each nonterminal (its unique rule) uses only terminals
  and nonterminals with smaller numbers, and the start symbol is the last one. Its size is the
  total length of the right-hand sides.
* Letters are natural numbers (any finite alphabet, given with the string). A grammar is a list of
  right-hand sides `List (List Sym)`; `Sym.t a` is the letter `a`, `Sym.n j` the nonterminal `j`.
  The string generated is the expansion of the last nonterminal.
* Constant factor: one constant `C` with `size (output) ≤ C * size G` for every grammar `G` of
  the input string, hence `≤ C` times the smallest size.
* Polynomial time: a deterministic polynomial-time finite-alphabet TM2 machine (Mathlib's
  `Turing.TM2ComputableInPolyTime`) with input and output alphabet `Bool`.
* Encoding: two-bit symbols `[true, d]` (digit `d`) and `[false, true]` (end of a number). The input
  is the letters of `w`, each as its binary digits (`Nat.bits`) and end. In the output, a symbol is
  a tag (`[true, true]` letter, `[true, false]` nonterminal) followed by its number in binary and
  end; each right-hand side is followed by `[false, false]`.

`main` states the positive answer. Its negation answers the question too.
-/

namespace OMA.S_g_smallest_grammar_constant

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- A symbol of a right-hand side: a letter or a nonterminal. -/
inductive Sym
  | t (a : ℕ)
  | n (j : ℕ)

/-- A straight-line grammar: the right-hand sides of the nonterminals `0, 1, …`. -/
abbrev Grammar := List (List Sym)

/-- Every right-hand side uses only earlier nonterminals, and there is a start symbol. -/
def Grammar.Valid (G : Grammar) : Prop :=
  G ≠ [] ∧ ∀ i : Fin G.length, ∀ j, Sym.n j ∈ G[i] → j < i.val

/-- The expansions of the nonterminals, in order. -/
def Grammar.expansions (G : Grammar) : List (List ℕ) :=
  G.foldl (fun acc rhs => acc ++ [rhs.flatMap fun
    | Sym.t a => [a]
    | Sym.n j => acc.getD j []]) []

/-- The string generated: the expansion of the last nonterminal. -/
def Grammar.word (G : Grammar) : List ℕ :=
  G.expansions.getLastD []

/-- The size: the total length of the right-hand sides. -/
def Grammar.size (G : Grammar) : ℕ :=
  (G.map List.length).sum

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- A natural number in binary, then end of a number. -/
def encodeNat (m : ℕ) : List Bool := (Nat.bits m).flatMap digit ++ [false, true]

/-- The input string. -/
def encodeWord (w : List ℕ) : List Bool := w.flatMap encodeNat

/-- Encoding of a symbol. -/
def encodeSym : Sym → List Bool
  | Sym.t a => [true, true] ++ encodeNat a
  | Sym.n j => [true, false] ++ encodeNat j

/-- Encoding of a grammar. -/
def encodeGrammar (G : Grammar) : List Bool :=
  G.flatMap fun rhs => rhs.flatMap encodeSym ++ [false, false]

/-- The smallest grammar problem has a polynomial-time constant-factor approximation. -/
theorem main :
    ∃ (C : ℕ) (g : List Bool → List Bool), PolyTimeFun g ∧
      ∀ (w : List ℕ) (G : Grammar), G.Valid → G.word = w →
        ∃ G' : Grammar, g (encodeWord w) = encodeGrammar G' ∧ G'.Valid ∧ G'.word = w ∧
          G'.size ≤ C * G.size := by
  sorry

end OMA.S_g_smallest_grammar_constant
