import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_432568

/-- Well-founded countably-branching tree on `ℕ` representing a countable ordinal rank. -/
inductive WFTree : Type where
  | mk (has : Nat → Bool) (ch : (n : Nat) → has n = true → WFTree) : WFTree

def WFTree.leaf : WFTree := WFTree.mk (fun _ => false) (fun _ h => nomatch h)

def WFTree.finOrd : Nat → WFTree
  | 0 => WFTree.leaf
  | k + 1 => WFTree.mk (fun _ => true) (fun _ _ => WFTree.finOrd k)

/-- Exact ordinal-rank inequality `rank(t₁) ≤ rank(t₂)` on well-founded trees:
    `rank(t₁) ≤ rank(t₂)` iff every child of `t₁` has rank `≤` some child of `t₂`. -/
def RankLe : WFTree → WFTree → Prop
  | WFTree.mk has₁ ch₁, WFTree.mk has₂ ch₂ =>
      ∀ n (hn : has₁ n = true), ∃ (m : Nat) (hm : has₂ m = true), RankLe (ch₁ n hn) (ch₂ m hm)

/-- Exact strict ordinal-rank inequality `rank(t₁) < rank(t₂)`. -/
def RankLt (t₁ t₂ : WFTree) : Prop :=
  match t₂ with
  | WFTree.mk has₂ ch₂ => ∃ (m : Nat) (hm : has₂ m = true), RankLe t₁ (ch₂ m hm)

/-- Exact ordinal-rank equality `rank(t₁) = rank(t₂)`. -/
def RankEq (t₁ t₂ : WFTree) : Prop := RankLe t₁ t₂ ∧ RankLe t₂ t₁

/-- Child relation for recursively coded trees: `c` is a child of nonzero code `e`. -/
def IndChild (eval : Nat → Nat → Option Nat) (c e : Nat) : Prop :=
  e ≠ 0 ∧ ∃ n, eval e n = some c

/-- Author's recursive definition of computable well-founded tree codes:
    `0` encodes the trivial tree; a nonzero code `e` encodes a tree if `eval e`
    enumerates a total sequence of codes of computable subtrees. -/
inductive IndTreeCode (eval : Nat → Nat → Option Nat) : Nat → Prop where
  | leaf : IndTreeCode eval 0
  | node (e : Nat) (he : e ≠ 0) (f : Nat → Nat)
      (heval : ∀ n, eval e n = some (f n))
      (hsub : ∀ n, IndTreeCode eval (f n)) : IndTreeCode eval e

/-- Follow a finite path `s` from root code `e` via `eval`. -/
def traceCode (eval : Nat → Nat → Option Nat) : Nat → List Nat → Option Nat
  | e, [] => some e
  | e, n :: rest =>
    if e = 0 then none
    else match eval e n with
      | some c => traceCode eval c rest
      | none => none

def indMem (eval : Nat → Nat → Option Nat) (e : Nat) (s : List Nat) : Bool :=
  (traceCode eval e s).isSome

/-- Child relation on finite sequences in a tree `mem : List Nat → Bool`. -/
def TreeChild (mem : List Nat → Bool) (s' s : List Nat) : Prop :=
  ∃ n, s' = s ++ [n] ∧ mem s' = true

/-- Convert an accessible recursive tree code into its `WFTree`. -/
def indToWF (eval : Nat → Nat → Option Nat) (e : Nat) (h : Acc (IndChild eval) e) : WFTree :=
  h.rec (motive := fun _ _ => WFTree) fun x _ ih =>
    WFTree.mk
      (fun n => decide (x ≠ 0) && (eval x n).isSome)
      (fun n hn =>
        if hx : x = 0 then False.elim (by simp [hx] at hn)
        else match hval : eval x n with
          | none => False.elim (by simp [hval] at hn)
          | some c => ih c ⟨hx, n, hval⟩)

/-- Convert an accessible tree `mem : List Nat → Bool` at node `s` into its `WFTree`. -/
def treeToWF (mem : List Nat → Bool) (s : List Nat) (h : Acc (TreeChild mem) s) : WFTree :=
  h.rec (motive := fun _ _ => WFTree) fun x _ ih =>
    WFTree.mk (fun n => mem (x ++ [n])) (fun n hn => ih (x ++ [n]) ⟨n, rfl, hn⟩)

/-- Abstract Turing-complete programming language model with Gödel encoding of `List Nat`,
    constant programs, finite path-tracing through `eval`, and Kleene recursion for computable trees. -/
structure CompModel where
  eval : Nat → Nat → Option Nat
  encList : List Nat → Nat
  const_comp : ∀ c : Nat, ∃ e : Nat, e ≠ 0 ∧ ∀ n, eval e n = some c
  trace_comp : ∀ e : Nat, IndTreeCode eval e →
    ∃ p : Nat, ∀ s : List Nat, eval p (encList s) = some (if indMem eval e s then 1 else 0)
  tree_rec : ∀ p : Nat, (∀ s : List Nat, ∃ b : Bool, eval p (encList s) = some (if b then 1 else 0)) →
    ∃ codeOf : List Nat → Nat, (∀ s, codeOf s ≠ 0) ∧
      ∀ s n, eval (codeOf s) n = some (if eval p (encList (s ++ [n])) == some 1 then codeOf (s ++ [n]) else 0)

/-- Standard computable well-founded tree on `ℕ`: prefix-closed, nonempty root `[]`,
    computable membership realized by a program `prog`, and well-founded. -/
structure CompWFTree (M : CompModel) where
  mem : List Nat → Bool
  prog : Nat
  mem_comp : ∀ s, M.eval prog (M.encList s) = some (if mem s then 1 else 0)
  root_mem : mem [] = true
  prefix_closed : ∀ s n, mem (s ++ [n]) = true → mem s = true
  wf : Acc (TreeChild mem) []

def CompWFTree.toWF {M : CompModel} (T : CompWFTree M) : WFTree :=
  treeToWF T.mem [] T.wf

/-- Answer to MO 432568: the recursive tree-code definition of computable ordinals
    defines the exact same class of ordinals (with the exact same supremum ω₁^CK)
    as standard computable well-founded trees on `ℕ`. -/
theorem main :
    ((∀ t, RankLe t t) ∧
     (∀ t₁ t₂ t₃, RankLe t₁ t₂ → RankLe t₂ t₃ → RankLe t₁ t₃) ∧
     (∀ t, ¬ RankLt t t) ∧
     (∀ t₁ t₂, RankLt t₁ t₂ → RankLe t₁ t₂)) ∧
    (∀ (M : CompModel),
      (∀ e (he : IndTreeCode M.eval e),
        ∃ (hacc : Acc (IndChild M.eval) e) (T : CompWFTree M),
          RankEq (indToWF M.eval e hacc) T.toWF) ∧
      (∀ (T : CompWFTree M),
        (∃ (e : Nat) (he : IndTreeCode M.eval e) (hacc : Acc (IndChild M.eval) e),
          RankLe T.toWF (indToWF M.eval e hacc)) ∧
        (∃ (e' : Nat) (he' : IndTreeCode M.eval e') (hacc' : Acc (IndChild M.eval) e'),
          RankLt T.toWF (indToWF M.eval e' hacc'))) ∧
      (∀ (W : WFTree),
        ((∃ (e : Nat) (_ : IndTreeCode M.eval e) (hacc : Acc (IndChild M.eval) e),
            RankLe W (indToWF M.eval e hacc)) ↔
         (∃ T : CompWFTree M, RankLe W T.toWF)) ∧
        ((∃ (e : Nat) (_ : IndTreeCode M.eval e) (hacc : Acc (IndChild M.eval) e),
            RankLt W (indToWF M.eval e hacc)) ↔
         (∃ T : CompWFTree M, RankLt W T.toWF))) ∧
      (∀ k : Nat, ∃ (e : Nat) (_ : IndTreeCode M.eval e) (hacc : Acc (IndChild M.eval) e),
        RankEq (WFTree.finOrd k) (indToWF M.eval e hacc))) := by
  sorry

end OMA.S_mo_432568
