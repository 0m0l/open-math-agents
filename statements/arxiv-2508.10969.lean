import Mathlib

/-!
# Promotion digraphs

Source: Rebecca Patrias, Oliver Pechenik, and Jessica Striker, *Promotion digraphs*,
https://arxiv.org/abs/2508.10969, Definition 3.11 and Conjecture 3.28.
-/

namespace OMA.S_arxiv_2508_10969

/-- Entries of a rectangular tableau in the alphabet `[q]`. A Lean label of value
`k` denotes the paper's label `k + 1`. The shape has positive row and column counts. -/
structure Tableau (q : ℕ) where
  rows : ℕ
  cols : ℕ
  rows_pos : 0 < rows
  cols_pos : 0 < cols
  entry : Fin rows × Fin cols → Fin q

def Tableau.Increasing {q : ℕ} (T : Tableau q) : Prop :=
  (∀ i, StrictMono (fun j => T.entry (i, j))) ∧
  (∀ j, StrictMono (fun i => T.entry (i, j)))

abbrev Box (r c : ℕ) := Fin r × Fin c
abbrev Board (r c q : ℕ) := Box r c → Option (Fin q)

private def directlyBelow {r c : ℕ} (a b : Box r c) : Bool :=
  decide (a.1.val + 1 = b.1.val ∧ a.2 = b.2)

private def adjacent {r c : ℕ} (a b : Box r c) : Bool :=
  directlyBelow a b || directlyBelow b a ||
    decide (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val))

private def boxes (r c : ℕ) : List (Box r c) :=
  (List.finRange r).flatMap fun i => (List.finRange c).map fun j => (i, j)

/-- One stage of the simultaneous swap in the definition of K-gromotion. -/
private def slide {r c q : ℕ} (a : Fin q) (B : Board r c q) : Board r c q :=
  fun x =>
    if B x == none && (boxes r c).any (fun y => adjacent x y && B y == some a) then
      some a
    else if B x == some a && (boxes r c).any (fun y => adjacent x y && B y == none) then
      none
    else B x

private def clockwise {q : ℕ} (a : Fin q) (offset : ℕ) : Fin q :=
  ⟨(a.val + offset) % q, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- The current alphabet starts at `a`. Erase that label, slide along the remaining
labels in cyclic order, and fill each final dot with `a`. The Boolean record
notes each upward movement across a boundary between consecutive rows. -/
private def gromotion {r c q : ℕ} (a : Fin q) (T : Box r c → Fin q) :
    (Box r c → Fin q) × (Fin r → Fin q → Bool) :=
  let start : Board r c q := fun x => if T x = a then none else some (T x)
  let result : Board r c q × (Fin r → Fin q → Bool) := (List.range (q - 1)).foldl
    (fun (B, prior) k =>
      let b := clockwise a (k + 1)
      (slide b B, fun i v => prior i v ||
        (v == b && (boxes r c).any (fun x : Box r c =>
          x.1 == i && B x == none && (boxes r c).any (fun y =>
            directlyBelow x y && B y == some b)))))
    (start, fun _ _ => false)
  (fun x => (result.1 x).getD a, result.2)

/-- The labelled graphs `prom₁,…,promᵣ₋₁`, in order. A graph is represented by
its adjacency relation on the fixed alphabet, so isolated vertices are retained. -/
def Tableau.promotionDigraphs {q : ℕ} (T : Tableau q) :
    List (Fin q → Fin q → Bool) :=
  let result : (Box T.rows T.cols → Fin q) × (Fin T.rows → Fin q → Fin q → Bool) :=
    (List.finRange q).foldl
    (fun (U, prior) a =>
      let (V, step) := gromotion a U
      (V, fun i s t => if s = a then step i t else prior i s t))
    (T.entry, fun _ _ _ => false)
  (List.finRange (T.rows - 1)).map fun i =>
    result.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩

/-- Conjecture 3.28 as printed: two rectangular increasing tableaux with the
same tuple of promotion digraphs are equal. -/
theorem main : ∀ (q : ℕ) (T U : Tableau q), T.Increasing → U.Increasing →
    T.promotionDigraphs = U.promotionDigraphs → T = U := by
  sorry

end OMA.S_arxiv_2508_10969
