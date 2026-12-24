import Mathlib

/-!
# The algebraic shadow of a grammar

Source: https://samsa-workshop.github.io/2026/
Credit: @nlhoahiep

Question, as the problem states it: "Given a context-free grammar over letters a1..ak and an n x n
matrix with rational entries for each letter, let S be the set of matrices obtained by multiplying
along the words of the language. Can one compute the smallest finite union of linear subspaces of
the space of n x n matrices that contains S?"

Conventions:
* A grammar over `k` letters with `t` nonterminals is a list of rules `(A, rhs)` with
  `A : Fin t` and `rhs : List (Fin t ⊕ Fin k)` (nonterminals and letters); the start symbol is `0`
  (so `t ≥ 1`). `Derives` is the usual derivation relation on strings of symbols, and the language
  is the set of words of letters derived from the start symbol.
* An `n × n` rational matrix is `Mat n = Fin n → Fin n → ℚ` (so it is `Primcodable`; `Matrix.of`
  turns it into a `Matrix`). For `M : Fin k → Mat n`, `prod M w` multiplies the matrices along `w`
  in order (the empty word gives `1`), and `S` is the image of the language under `prod M`.
* A finite union of linear subspaces is given by a list of finite spanning sets of matrices; the
  union is the union of their `Submodule.span`s. "Smallest" is: it contains `S` and is contained in
  every finite union of subspaces that contains `S`.
* "Can one compute" is: some computable function of the rules and the matrices outputs such a list
  (rules and rational matrices are `Primcodable`; `ℚ` is denumerable).

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_zariski_closure_context_free

/-- An `n × n` matrix of rationals, as `Primcodable` data. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → ℚ

/-- A grammar symbol: a nonterminal or a letter. -/
abbrev Symb (t k : ℕ) := Fin t ⊕ Fin k

/-- A grammar: its list of rules. -/
abbrev Gram (t k : ℕ) := List (Fin t × List (Symb t k))

/-- One derivation step: rewrite one nonterminal by a rule. -/
def Step {t k : ℕ} (G : Gram t k) (u v : List (Symb t k)) : Prop :=
  ∃ (p s : List (Symb t k)) (A : Fin t) (rhs : List (Symb t k)),
    (A, rhs) ∈ G ∧ u = p ++ [Sum.inl A] ++ s ∧ v = p ++ rhs ++ s

/-- The language of the grammar: words of letters derived from the start symbol `0`. -/
def language {t k : ℕ} (G : Gram t k) (htk : 0 < t) : Set (List (Fin k)) :=
  {w | Relation.ReflTransGen (Step G) [Sum.inl ⟨0, htk⟩] (w.map Sum.inr)}

/-- The product of the matrices along the word `w`. -/
def prod {k n : ℕ} (M : Fin k → Mat n) (w : List (Fin k)) : Mat n :=
  Matrix.of.symm ((w.map fun a => (Matrix.of (M a) : Matrix (Fin n) (Fin n) ℚ)).prod)

/-- The union of the subspaces spanned by the given finite sets of matrices. -/
def unionOf {n : ℕ} (B : List (List (Mat n))) : Set (Mat n) :=
  ⋃ b ∈ B, {x : Mat n | (Matrix.of x : Matrix (Fin n) (Fin n) ℚ) ∈
    Submodule.span ℚ {y : Matrix (Fin n) (Fin n) ℚ | ∃ z ∈ b, y = Matrix.of z}}

/-- `B` describes the smallest finite union of linear subspaces containing `S`. -/
def IsSmallest {n : ℕ} (S : Set (Mat n))
    (B : List (List (Mat n))) : Prop :=
  S ⊆ unionOf B ∧ ∀ C, S ⊆ unionOf C → unionOf B ⊆ unionOf C

/-- The smallest finite union of linear subspaces containing the matrix products along a
context-free language is computable. -/
theorem main : ∀ t k n : ℕ, ∀ htk : 0 < t,
    ∃ F : Gram t k × (Fin k → Mat n) →
        List (List (Mat n)),
      Computable F ∧ ∀ (G : Gram t k) (M : Fin k → Mat n),
        IsSmallest (prod M '' language G htk) (F (G, M)) := by
  sorry

end OMA.S_zariski_closure_context_free
