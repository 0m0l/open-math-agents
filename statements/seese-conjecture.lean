import Mathlib.Computability.Partrec
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic

/-!
# Seese's conjecture: does a decidable MSO theory force bounded clique-width?

Source: https://doi.org/10.1016/j.jctb.2006.04.003
Credit: @592pmp4wyd-dot

Let `C` be a class of finite graphs. Its MSO theory is the set of monadic
second-order sentences (quantifying over vertices and vertex sets, adjacency
only) true in every graph of `C`. Conjecture: if the MSO theory of `C` is
decidable, then the graphs of `C` have bounded clique-width.

Formalization notes:

* A class is `C : ∀ n, Set (SimpleGraph (Fin n))`; the empty graph (`n = 0`)
  is allowed. Membership need not be isomorphism-closed, which does not
  affect the statement: the MSO theory and clique-width of a graph depend
  only on its isomorphism type.
* MSO₁ syntax is defined from scratch: vertex and vertex-set variables are
  indexed by naturals; atoms are adjacency, equality of vertex variables,
  and membership of a vertex variable in a set variable; formulas are closed
  under negation, conjunction, and existential quantification over a vertex
  variable or a set variable (disjunction, implication and universal
  quantification are definable from these). A sentence is a formula with no
  free vertex or set variables.
* Semantics is relative to assignments. A vertex assignment takes values in
  `Option (Fin n)`, with `none` meaning "unassigned" (atoms mentioning an
  unassigned variable are false); this makes sentence truth in the empty
  graph come out right, where no assignment `ℕ → Fin 0` exists. A sentence
  is evaluated at the everywhere-unassigned assignment, which is legitimate
  because every variable occurrence in a sentence is bound.
* Decidability of the theory is with respect to the explicit Gödel code
  `code` below (built from `Nat.pair`, proved injective in this file): a
  computable `f : ℕ → Bool` decides, on the code of each sentence, whether
  the sentence is true in every graph of `C`.
* Clique-width is via `k`-expressions: a single vertex with a label in
  `Fin k`, disjoint union, relabelling `i ↦ j`, and adding all edges between
  the label-`i` and label-`j` classes (`i ≠ j`; the operation with `i = j`
  is the identity, so it adds nothing). An empty expression is included so
  that the empty graph has clique-width `0`; union with it changes nothing.
  A graph has clique-width at most `k` when it is isomorphic, via a bijection
  respecting adjacency, to the graph of some `k`-expression.
-/

namespace OMA.S_seese_conjecture

/-- MSO₁ formulas over graphs: vertex variables and vertex-set variables are
indexed by naturals. -/
inductive Formula where
  | adj : ℕ → ℕ → Formula
  | eq : ℕ → ℕ → Formula
  | mem : ℕ → ℕ → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | existsVertex : ℕ → Formula → Formula
  | existsSet : ℕ → Formula → Formula
deriving DecidableEq

/-- Free vertex variables of a formula. -/
def freeVertex : Formula → Finset ℕ
  | .adj a b => {a, b}
  | .eq a b => {a, b}
  | .mem a _ => {a}
  | .not φ => freeVertex φ
  | .and φ ψ => freeVertex φ ∪ freeVertex ψ
  | .existsVertex a φ => freeVertex φ \ {a}
  | .existsSet _ φ => freeVertex φ

/-- Free vertex-set variables of a formula. -/
def freeSet : Formula → Finset ℕ
  | .adj _ _ => ∅
  | .eq _ _ => ∅
  | .mem _ X => {X}
  | .not φ => freeSet φ
  | .and φ ψ => freeSet φ ∪ freeSet ψ
  | .existsVertex _ φ => freeSet φ
  | .existsSet X φ => freeSet φ \ {X}

/-- A sentence has no free variables of either sort. -/
def IsSentence (φ : Formula) : Prop :=
  freeVertex φ = ∅ ∧ freeSet φ = ∅

/-- Satisfaction in a finite graph under vertex and set assignments.
`none` means a vertex variable is unassigned; atoms mentioning an
unassigned variable are false. -/
def Holds {n : ℕ} (G : SimpleGraph (Fin n)) (σ : ℕ → Option (Fin n))
    (τ : ℕ → Set (Fin n)) : Formula → Prop
  | .adj a b => ∃ u v, σ a = some u ∧ σ b = some v ∧ G.Adj u v
  | .eq a b => ∃ u, σ a = some u ∧ σ b = some u
  | .mem a X => ∃ u, σ a = some u ∧ u ∈ τ X
  | .not φ => ¬ Holds G σ τ φ
  | .and φ ψ => Holds G σ τ φ ∧ Holds G σ τ ψ
  | .existsVertex a φ => ∃ v, Holds G (Function.update σ a (some v)) τ φ
  | .existsSet X φ => ∃ S, Holds G σ (Function.update τ X S) φ

/-- Truth of a sentence in a graph, evaluated at the everywhere-unassigned
assignment (every variable occurrence in a sentence is bound, so this is
independent of the initial assignment). -/
def TrueIn {n : ℕ} (G : SimpleGraph (Fin n)) (φ : Formula) : Prop :=
  Holds G (fun _ => none) (fun _ => ∅) φ

/-- An explicit Gödel code for formulas, built from `Nat.pair`. -/
def code : Formula → ℕ
  | .adj a b => Nat.pair 0 (Nat.pair a b)
  | .eq a b => Nat.pair 1 (Nat.pair a b)
  | .mem a X => Nat.pair 2 (Nat.pair a X)
  | .not φ => Nat.pair 3 (code φ)
  | .and φ ψ => Nat.pair 4 (Nat.pair (code φ) (code ψ))
  | .existsVertex a φ => Nat.pair 5 (Nat.pair a (code φ))
  | .existsSet X φ => Nat.pair 6 (Nat.pair X (code φ))

def pair_inj {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) :
    a = c ∧ b = d := by
  have h' := congrArg Nat.unpair h
  simpa using h'

/-- The Gödel code is injective, so deciding on codes is deciding on
sentences. -/
def code_injective : Function.Injective code := by
  intro φ
  induction φ with
  | adj a b =>
      intro ψ h
      cases ψ <;> simp only [code] at h <;> obtain ⟨hTag, hPay⟩ := pair_inj h
      · obtain ⟨rfl, rfl⟩ := pair_inj hPay
        rfl
      all_goals omega
  | eq a b =>
      intro ψ h
      cases ψ <;> simp only [code] at h <;> obtain ⟨hTag, hPay⟩ := pair_inj h
      · omega
      · obtain ⟨rfl, rfl⟩ := pair_inj hPay
        rfl
      all_goals omega
  | mem a X =>
      intro ψ h
      cases ψ <;> simp only [code] at h <;> obtain ⟨hTag, hPay⟩ := pair_inj h
      · omega
      · omega
      · obtain ⟨rfl, rfl⟩ := pair_inj hPay
        rfl
      all_goals omega
  | not φ ih =>
      intro ψ h
      cases ψ <;> simp only [code] at h <;> obtain ⟨hTag, hPay⟩ := pair_inj h
      · omega
      · omega
      · omega
      · exact congrArg Formula.not (ih hPay)
      all_goals omega
  | and φ ψ ihφ ihψ =>
      intro θ h
      cases θ <;> simp only [code] at h <;> obtain ⟨hTag, hPay⟩ := pair_inj h
      · omega
      · omega
      · omega
      · omega
      · exact congrArg₂ Formula.and (ihφ (pair_inj hPay).1) (ihψ (pair_inj hPay).2)
      all_goals omega
  | existsVertex a φ ih =>
      intro ψ h
      cases ψ <;> simp only [code] at h <;> obtain ⟨hTag, hPay⟩ := pair_inj h
      · omega
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨rfl, h2⟩ := pair_inj hPay
        rw [ih h2]
      · omega
  | existsSet X φ ih =>
      intro ψ h
      cases ψ <;> simp only [code] at h <;> obtain ⟨hTag, hPay⟩ := pair_inj h
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨rfl, h2⟩ := pair_inj hPay
        rw [ih h2]

/-- The MSO theory of `C` (sentences true in every graph of `C`) is
decidable: a computable function decides it on Gödel codes of sentences. -/
def DecidableMSOTheory (C : ∀ n, Set (SimpleGraph (Fin n))) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : Formula, IsSentence φ →
    (f (code φ) = true ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n → TrueIn G φ)

/-- `k`-expressions for clique-width: empty graph, a single labelled vertex,
disjoint union, relabelling, and adding all edges between two label
classes. -/
inductive Expr (k : ℕ) where
  | empty : Expr k
  | single : Fin k → Expr k
  | union : Expr k → Expr k → Expr k
  | relabel : Fin k → Fin k → Expr k → Expr k
  | addEdges : Fin k → Fin k → Expr k → Expr k

/-- The vertex type of a `k`-expression. -/
def VExpr {k : ℕ} : Expr k → Type
  | .empty => Empty
  | .single _ => Unit
  | .union a b => VExpr a ⊕ VExpr b
  | .relabel _ _ e => VExpr e
  | .addEdges _ _ e => VExpr e

/-- The label of each vertex of a `k`-expression. -/
def lab {k : ℕ} : (e : Expr k) → VExpr e → Fin k
  | .empty => fun x => Empty.elim x
  | .single i => fun _ => i
  | .union a b => Sum.elim (lab a) (lab b)
  | .relabel i j e => fun x => if lab e x = i then j else lab e x
  | .addEdges _ _ e => lab e

/-- Adjacency in the graph of a `k`-expression. Adding edges between label
classes `i` and `j` is the identity when `i = j`, matching the standard
operation set where `i ≠ j` is required. -/
def exprAdj {k : ℕ} : (e : Expr k) → VExpr e → VExpr e → Prop
  | .empty => fun _ _ => False
  | .single _ => fun _ _ => False
  | .union a b => fun x y =>
      match x, y with
      | Sum.inl x, Sum.inl y => exprAdj a x y
      | Sum.inr x, Sum.inr y => exprAdj b x y
      | _, _ => False
  | .relabel _ _ e => exprAdj e
  | .addEdges i j e => fun x y =>
      exprAdj e x y ∨ (x ≠ y ∧ i ≠ j ∧
        ((lab e x = i ∧ lab e y = j) ∨ (lab e x = j ∧ lab e y = i)))

/-- A finite graph has clique-width at most `k` when it is isomorphic to
the graph of some `k`-expression. -/
def HasCliqueWidthAtMost {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Expr k, ∃ φ : Fin n ≃ VExpr e,
    ∀ u v, G.Adj u v ↔ exprAdj e (φ u) (φ v)

/-- Seese's conjecture: a class of finite graphs with decidable MSO theory
has bounded clique-width. -/
theorem main :
    ∀ C : ∀ n, Set (SimpleGraph (Fin n)), DecidableMSOTheory C →
      ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n →
        HasCliqueWidthAtMost k G := by
  sorry

end OMA.S_seese_conjecture
