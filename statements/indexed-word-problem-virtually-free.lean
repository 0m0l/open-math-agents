import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Relation

/-!
# Groups with an indexed word problem: only the virtually free ones?

Source: https://arxiv.org/abs/2609.13871
Credit: @592pmp4wyd-dot

If the set of words that represent `1` in a finitely generated group is an
indexed language, must the group contain a free subgroup of finite index?

Formalization choices:
* The group is given by finitely many generators `gen : Fin n → G` with
  `Subgroup.closure (Set.range gen) = ⊤`. Words are over the alphabet
  `Fin n ⊕ Fin n`, where `Sum.inl i` is the generator `gen i` and
  `Sum.inr i` is its inverse; a word is in the word problem when the product
  of its letters, in order, equals `1` (the empty word included).
* "Indexed language" is the Hopcroft–Ullman form of Aho's indexed grammars:
  finitely many nonterminals and index symbols (flags), a start symbol, and
  finitely many productions of the three forms
  `A[σ] → α[σ]` (expand, copying the stack `σ` to every nonterminal of `α`),
  `A[σ] → B[fσ]` (push `f`), and `A[fσ] → α[σ]` (pop `f`),
  where `α` is a string of terminals and nonterminals. Derivations start
  from the start symbol with the empty stack; the language is the set of
  terminal strings derivable from it.
* "Contain a free subgroup of finite index" is the existence of a subgroup
  `H` with `H.FiniteIndex` and `IsFreeGroup H` (the trivial group counts as
  free of rank `0`, as it should: finite groups are virtually free).
-/

namespace OMA.S_indexed_word_problem_virtually_free

/-- Attach the stack `σ` to every nonterminal in the string `α`, leaving
terminals unchanged: this is the notation `α[σ]` for indexed grammars. -/
def attach {T N F : Type} (σ : List F) (α : List (T ⊕ N)) :
    List (T ⊕ (N × List F)) :=
  α.map (Sum.map id fun B => (B, σ))

/-- One derivation step of an indexed grammar with nonterminals `N`, flags
`F` and terminals `T`, given by its finite sets of expand productions
`A → α`, push productions `A → B f` and pop productions `A f → α`.
A sentential form is a list of terminals and of nonterminals carrying a
stack of flags (head of the list = top of the stack). -/
def IndexedStep {T N F : Type}
    (expand : Set (N × List (T ⊕ N))) (push : Set (N × N × F))
    (pop : Set (N × F × List (T ⊕ N))) :
    List (T ⊕ (N × List F)) → List (T ⊕ (N × List F)) → Prop :=
  fun form form' =>
    ∃ (pre post : List (T ⊕ (N × List F))) (A : N) (σ : List F),
      form = pre ++ Sum.inr (A, σ) :: post ∧
        ((∃ α, (A, α) ∈ expand ∧ form' = pre ++ attach σ α ++ post) ∨
          (∃ B f, (A, B, f) ∈ push ∧
            form' = pre ++ Sum.inr (B, f :: σ) :: post) ∨
          (∃ f σ' α, σ = f :: σ' ∧ (A, f, α) ∈ pop ∧
            form' = pre ++ attach σ' α ++ post))

/-- A language over the terminal alphabet `T` is indexed if it is generated
by some indexed grammar: finitely many nonterminals and flags, a start
symbol, and finitely many expand, push and pop productions, with derivations
starting from the start symbol carrying the empty stack. -/
def IsIndexedLanguage {T : Type} (L : Set (List T)) : Prop :=
  ∃ (N F : Type) (_ : Fintype N) (_ : Fintype F) (S : N)
    (expand : Set (N × List (T ⊕ N))) (push : Set (N × N × F))
    (pop : Set (N × F × List (T ⊕ N))),
    expand.Finite ∧ push.Finite ∧ pop.Finite ∧
      L = {w | Relation.ReflTransGen (IndexedStep expand push pop)
        [Sum.inr (S, [])] (w.map Sum.inl)}

/-- The word problem of the generating set `gen`: the words over the
generators and their inverses whose product, in order, is `1`. -/
def wordProblem {G : Type*} [Group G] {n : ℕ} (gen : Fin n → G) :
    Set (List (Fin n ⊕ Fin n)) :=
  {w | (w.map fun a => Sum.elim gen (fun i => (gen i)⁻¹) a).prod = 1}

/-- If the word problem of a finitely generated group is an indexed
language, then the group contains a free subgroup of finite index. -/
theorem main : ∀ (G : Type*) [Group G] (n : ℕ) (gen : Fin n → G),
    Subgroup.closure (Set.range gen) = ⊤ →
    IsIndexedLanguage (wordProblem gen) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  sorry

end OMA.S_indexed_word_problem_virtually_free
