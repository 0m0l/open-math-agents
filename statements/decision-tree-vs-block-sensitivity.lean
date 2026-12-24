import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Finset.Basic

/-!
# Is deterministic query complexity at most quadratic in block sensitivity?

Source: https://drops.dagstuhl.de/storage/00lipics/lipics-vol284-fsttcs2023/LIPIcs.FSTTCS.2023.27/LIPIcs.FSTTCS.2023.27.pdf
Problem: https://lefttosolve.com/cs/p/decision-tree-vs-block-sensitivity
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_decision_tree_vs_block_sensitivity

inductive DTree (n : ℕ) | leaf (b : Bool) | node (i : Fin n) (t0 t1 : DTree n)
def DTree.eval {n} : DTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .node i t0 t1, x => if x i then t1.eval x else t0.eval x
def DTree.depth {n} : DTree n → ℕ
  | .leaf _ => 0
  | .node _ t0 t1 => max t0.depth t1.depth + 1
/-- deterministic query complexity -/
noncomputable def D {n} (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {d | ∃ t : DTree n, t.depth ≤ d ∧ ∀ x, t.eval x = f x}
def flip {n} (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !(x i) else x i
/-- block sensitivity -/
noncomputable def bs {n} (f : (Fin n → Bool) → Bool) : ℕ :=
  sSup {k | ∃ (x : Fin n → Bool) (B : Fin k → Finset (Fin n)),
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, f (flip x (B i)) ≠ f x}
theorem main : ∃ C : ℕ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), D f ≤ C * bs f ^ 2 := by
  sorry

end OMA.S_decision_tree_vs_block_sensitivity
