import Mathlib.Logic.Equiv.Defs

/-!
# Uniform Sampling of the n-Slice of a Context-Free Language (MO #400830)
Source: https://mathoverflow.net/questions/400830/polynomial-time-algorithm-for-uniformly-sampling-the-n-slice-of-a-context-free-language
Formalizes uniform sampling from the `n`-slice `L(G) ∩ Σ^n` of a context-free grammar
in Chomsky Normal Form (`CNF N α`):
1. `allTrees G A n`: exact DP enumeration of all valid parse trees of root `A` and yield length `n`,
   satisfying soundness, completeness, and duplicate-freeness (`Nodup`).
2. **Unambiguous Uniform Sampling Bijection**: Whenever `G` is unambiguous (`IsUnambiguous G`),
   `(allTrees G A n).map ParseTree.yield` is duplicate-free (`Nodup`), yielding an explicit
   uniform sampling bijection `Fin ((allTrees G A n).length) ≃ {w : List α // InSlice G A n w}`.
3. **Ambiguity Obstruction Witness (`ambigG`)**: A concrete 3-nonterminal CNF grammar `ambigG`
   with `¬ IsUnambiguous ambigG` where `(allTrees ambigG 0 2).length = 2` yet both trees yield
   `[false, false]`, demonstrating naive parse-tree counting overcounts the `2`-slice.
4. **Unambiguous Witness (`unambigG`)**: A concrete unambiguous CNF grammar `unambigG`
   (`IsUnambiguous unambigG`) with `(allTrees unambigG 0 3).length = 1` generating `[true, true, false]`.
-/

namespace OMA.S_mo_400830

/-- A context-free grammar in Chomsky Normal Form with `N` nonterminals and alphabet `α`. -/
structure CNF (N : Nat) (α : Type) where
  termRules : List (Fin N × α)
  binRules : List (Fin N × Fin N × Fin N)
  term_nodup : termRules.Nodup
  bin_nodup : binRules.Nodup

/-- Binary parse tree for a CNF grammar. -/
inductive ParseTree (N : Nat) (α : Type) where
  | leaf : Fin N → α → ParseTree N α
  | node : Fin N → ParseTree N α → ParseTree N α → ParseTree N α
  deriving DecidableEq

def ParseTree.root {N : Nat} {α : Type} : ParseTree N α → Fin N
  | .leaf A _ => A
  | .node A _ _ => A

def ParseTree.yield {N : Nat} {α : Type} : ParseTree N α → List α
  | .leaf _ a => [a]
  | .node _ l r => l.yield ++ r.yield

def ValidTree {N : Nat} {α : Type} (G : CNF N α) : ParseTree N α → Prop
  | .leaf A a => (A, a) ∈ G.termRules
  | .node A l r => (A, l.root, r.root) ∈ G.binRules ∧ ValidTree G l ∧ ValidTree G r

def InSlice {N : Nat} {α : Type} (G : CNF N α) (A : Fin N) (n : Nat) (w : List α) : Prop :=
  w.length = n ∧ ∃ t : ParseTree N α, ValidTree G t ∧ t.root = A ∧ t.yield = w

def IsUnambiguous {N : Nat} {α : Type} (G : CNF N α) : Prop :=
  ∀ t₁ t₂ : ParseTree N α, ValidTree G t₁ → ValidTree G t₂ →
    t₁.root = t₂.root → t₁.yield = t₂.yield → t₁ = t₂

def allTrees {N : Nat} {α : Type} (G : CNF N α) (A : Fin N) : Nat → List (ParseTree N α)
  | 0 => []
  | 1 => (G.termRules.filter (fun p => decide (p.1 = A))).map (fun p => ParseTree.leaf A p.2)
  | m + 2 =>
    (G.binRules.filter (fun r => decide (r.1 = A))).flatMap fun r =>
      (List.range (m + 1)).flatMap fun k =>
        if hk : k < m + 1 then
          (allTrees G r.2.1 (k + 1)).flatMap fun l =>
            (allTrees G r.2.2 (m + 1 - k)).map fun rt =>
              ParseTree.node A l rt
        else []
termination_by n => n

def ambigG : CNF 3 Bool where
  termRules := [(⟨1, by omega⟩, false), (⟨2, by omega⟩, false)]
  binRules := [(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩),
               (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)]
  term_nodup := by decide
  bin_nodup := by decide

def unambigG : CNF 2 Bool where
  termRules := [(⟨0, by omega⟩, false), (⟨1, by omega⟩, true)]
  binRules := [(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)]
  term_nodup := by decide
  bin_nodup := by decide

theorem main :
    (∀ {N : Nat} {α : Type} (G : CNF N α) (A : Fin N) (n : Nat) (t : ParseTree N α),
      (t ∈ allTrees G A n ↔ ValidTree G t ∧ t.root = A ∧ t.yield.length = n) ∧
      (allTrees G A n).Nodup) ∧
    (∀ {N : Nat} {α : Type} [DecidableEq α] (G : CNF N α), IsUnambiguous G → ∀ (A : Fin N) (n : Nat),
      ((allTrees G A n).map ParseTree.yield).Nodup ∧
      Nonempty (Fin ((allTrees G A n).length) ≃ {w : List α // InSlice G A n w})) ∧
    (¬ IsUnambiguous ambigG ∧
      (allTrees ambigG ⟨0, by omega⟩ 2).length = 2 ∧
      ∀ t ∈ allTrees ambigG ⟨0, by omega⟩ 2, t.yield = [false, false]) ∧
    (IsUnambiguous unambigG ∧
      (allTrees unambigG ⟨0, by omega⟩ 3).length = 1 ∧
      ((allTrees unambigG ⟨0, by omega⟩ 3).map ParseTree.yield) = [[true, true, false]]) := by
  sorry

end OMA.S_mo_400830
