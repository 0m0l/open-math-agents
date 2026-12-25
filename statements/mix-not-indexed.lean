import Mathlib

/-!
# Is MIX an indexed language? (Marsh's conjecture)

Source: https://arxiv.org/abs/2609.13871 (Section 1.1.4: Marsh's conjecture MIX ∉ IL; see also
Sections 1.1.1 and 1.1.2)

The paper considers the language
  MIX = MIX_3 = { w ∈ {a, b, c}* : |w|_a = |w|_b = |w|_c },
where |w|_x denotes the number of occurrences of the letter x in w. Thus MIX consists of all
words over {a, b, c} with equally many occurrences of each letter, with no restriction on their
order: abc, cab, baacbc and the empty word ε belong to MIX, whereas baa and aabcc do not. MIX is
the word problem of ℤ² for the generators a ↦ (1, 0), b ↦ (0, 1), c ↦ (-1, -1). Writing IL for
the class of indexed languages, the paper records Marsh's conjecture (1985, reported by Gazdar,
1988) that MIX is not an indexed language, MIX ∉ IL, equivalently that the word problem of ℤ² is
not indexed, and says that to the author's knowledge this question remains open. The problem
asks: is there an indexed grammar that generates MIX?

The paper does not define indexed grammars; it cites Aho (1968). They are taken here in the
formulation of Hopcroft and Ullman (Introduction to Automata Theory, Languages, and Computation,
1979, Section 14.3): nonterminals, flags (also called indices), a start symbol S and finitely
many productions of three kinds, where α is any string of terminals and nonterminals, the empty
string included:
  A → α (copy),  A → B f (push),  A f → α (pop).
A sentential form is a string of terminals and of nonterminals carrying a stack of flags. One
derivation step rewrites one occurrence of a nonterminal, anywhere in the string:
  A[σ] ⇒ α[σ] by A → α,  A[σ] ⇒ B[fσ] by A → B f,  A[fσ] ⇒ α[σ] by A f → α,
where α[σ] gives the stack σ to every nonterminal of α and nothing to its terminals. The
language of the grammar is the set of terminal words derivable from S with the empty stack.

Conventions:
- Yes/no question: Marsh conjectured the negative, so main states that no indexed grammar over
  {a, b, c} generates MIX. A proof of the negation of main (an explicit grammar) settles the
  question the other way.
- The letters a, b, c are 0, 1, 2 : Fin 3, words are lists, |w|_x is List.count x w, and MIX is
  a Mathlib Language (Fin 3). The empty word is in MIX.
- The Hopcroft–Ullman formulation generates exactly Aho's indexed languages: an Aho production
  A → X₁ψ₁ ⋯ Xₖψₖ (each nonterminal Xᵢ gets the flag string ψᵢ pushed onto the copied stack) is
  a copy production followed by chains of push productions through fresh nonterminals, and an
  index production A → χ of a flag f is the pop production A f → χ; conversely copy, push and
  pop productions are special cases of Aho's productions and index productions.
- A stack is a List of flags whose head is the top. Sentential forms are lists of Mathlib's
  Symbol, a nonterminal symbol being a pair (A, σ) of a nonterminal and its stack.
- IndexedRule.copy A α, IndexedRule.push A B f and IndexedRule.pop A f α are the productions
  A → α, A → B f and A f → α. Right-hand sides may be empty, as in both definitions (without
  this ε could not be generated and main would hold trivially). IndexedGrammar.Produces is one
  derivation step and its reflexive transitive closure (Relation.ReflTransGen) is derivation.
- The productions form a finite List. As in Mathlib's ContextFreeGrammar, the nonterminals and
  the flags are arbitrary types in Type: only the finitely many that occur in the productions or
  as the start symbol can appear in a derivation, so this gives the same class of languages as
  finite alphabets of nonterminals and flags.

Not stated here: the Kanazawa–Salvati conjecture (MIX is not a well-nested multiple
context-free language), which Marsh's conjecture implies, and the paper's results on MIX_4 and
on well-nested multiple context-free grammars.

Credit: @cenyejinxi
-/

namespace OMA.S_mix_not_indexed

/-- A production of an indexed grammar in the Hopcroft–Ullman formulation, with terminals `T`,
nonterminals `N` and flags `F`. Write `A[σ]` for the nonterminal `A` carrying the stack `σ` and
`α[σ]` for the string `α` in which every nonterminal carries `σ`. -/
inductive IndexedRule (T N F : Type) where
  /-- `A → α`, used as `A[σ] ⇒ α[σ]`: the stack is copied to every nonterminal of `α`. -/
  | copy (A : N) (α : List (Symbol T N))
  /-- `A → B f`, used as `A[σ] ⇒ B[fσ]`: the flag `f` is pushed. -/
  | push (A B : N) (f : F)
  /-- `A f → α`, used as `A[fσ] ⇒ α[σ]`: the top flag `f` is popped and the rest of the stack
  is copied to every nonterminal of `α`. -/
  | pop (A : N) (f : F) (α : List (Symbol T N))

/-- An indexed grammar over the terminal alphabet `T`. -/
structure IndexedGrammar (T : Type) where
  /-- The nonterminals. -/
  NT : Type
  /-- The flags (indices). -/
  Flag : Type
  /-- The start symbol. -/
  initial : NT
  /-- The finitely many productions. -/
  rules : List (IndexedRule T NT Flag)

/-- `attach σ α` is the string `α[σ]`: every nonterminal of `α` carries the stack `σ` and the
terminals carry nothing. -/
def attach {T N F : Type} (σ : List F) (α : List (Symbol T N)) :
    List (Symbol T (N × List F)) :=
  α.map fun
    | Symbol.terminal a => Symbol.terminal a
    | Symbol.nonterminal B => Symbol.nonterminal (B, σ)

/-- One derivation step of `G`. A sentential form is a list of terminals and of nonterminals
carrying a stack of flags (head of the list = top of the stack); one occurrence of a nonterminal
`A[σ]`, between the parts `u` and `v`, is rewritten by a production of `G`. -/
inductive IndexedGrammar.Produces {T : Type} (G : IndexedGrammar T) :
    List (Symbol T (G.NT × List G.Flag)) → List (Symbol T (G.NT × List G.Flag)) → Prop
  /-- `A[σ] ⇒ α[σ]` by a production `A → α`. -/
  | copy (u v : List (Symbol T (G.NT × List G.Flag))) (A : G.NT) (σ : List G.Flag)
      (α : List (Symbol T G.NT)) (h : IndexedRule.copy A α ∈ G.rules) :
      IndexedGrammar.Produces G (u ++ Symbol.nonterminal (A, σ) :: v) (u ++ attach σ α ++ v)
  /-- `A[σ] ⇒ B[fσ]` by a production `A → B f`. -/
  | push (u v : List (Symbol T (G.NT × List G.Flag))) (A B : G.NT) (f : G.Flag)
      (σ : List G.Flag) (h : IndexedRule.push A B f ∈ G.rules) :
      IndexedGrammar.Produces G (u ++ Symbol.nonterminal (A, σ) :: v)
        (u ++ Symbol.nonterminal (B, f :: σ) :: v)
  /-- `A[fσ] ⇒ α[σ]` by a production `A f → α`. -/
  | pop (u v : List (Symbol T (G.NT × List G.Flag))) (A : G.NT) (f : G.Flag)
      (σ : List G.Flag) (α : List (Symbol T G.NT)) (h : IndexedRule.pop A f α ∈ G.rules) :
      IndexedGrammar.Produces G (u ++ Symbol.nonterminal (A, f :: σ) :: v)
        (u ++ attach σ α ++ v)

/-- The language generated by `G`: the words over `T` derivable in finitely many steps from the
start symbol carrying the empty stack. -/
def IndexedGrammar.language {T : Type} (G : IndexedGrammar T) : Language T :=
  {w | Relation.ReflTransGen G.Produces [Symbol.nonterminal (G.initial, [])]
    (w.map Symbol.terminal)}

/-- MIX = { w ∈ {a, b, c}* : |w|_a = |w|_b = |w|_c }, with a, b, c encoded as `0`, `1`, `2`. -/
def MIX : Language (Fin 3) :=
  {w | w.count 0 = w.count 1 ∧ w.count 1 = w.count 2}

/-- Marsh's conjecture: MIX is not an indexed language, that is, no indexed grammar over
{a, b, c} generates MIX. -/
theorem main : ¬ ∃ G : IndexedGrammar (Fin 3), G.language = MIX := by
  sorry

end OMA.S_mix_not_indexed
