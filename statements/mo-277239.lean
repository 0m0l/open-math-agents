import Mathlib

/-!
# A contractible space with no multiplication with strict unit
Source: https://mathoverflow.net/questions/277239

The asker wants a contractible space which admits no multiplication with a strict unit (i.e. is not an
H-space with strict unit). We give an explicit finite example: the five point T0 space `P` whose points are
`0, 1, 2, 3, 4`, with the specialization order `0, 1 < 2 < 3, 4` (and hence `0, 1 < 3, 4`), and open sets exactly
the up-sets. It is contractible (the point `2` is comparable to all points), but for every continuous map
`m : P × P → P` and every point `e` of `P`, it is false that `m e x = x` and `m x e = x` hold for all `x`.
-/

namespace OMA.S_mo_277239

/-- Five points `0, 1, 2, 3, 4`. -/
inductive P : Type
  | p0 | p1 | p2 | p3 | p4
  deriving DecidableEq

/-- The numerical rank of a point. -/
def P.rank : P → ℕ
  | .p0 => 0
  | .p1 => 1
  | .p2 => 2
  | .p3 => 3
  | .p4 => 4

/-- The partial order: `0, 1 < 2 < 3, 4` and `0, 1 < 3, 4`. -/
def P.le (x y : P) : Prop :=
  x = y ∨ (x.rank < 2 ∧ 2 ≤ y.rank) ∨ (x.rank = 2 ∧ 3 ≤ y.rank)

/-- The Alexandrov topology: the open sets are exactly the up-sets for `P.le`. -/
instance : TopologicalSpace P where
  IsOpen s := ∀ x ∈ s, ∀ y, P.le x y → y ∈ s
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun _ _ hs ht x hx y hxy => ⟨hs x hx.1 y hxy, ht x hx.2 y hxy⟩
  isOpen_sUnion := fun _ hS x ⟨t, ht, hx⟩ y hxy => ⟨t, ht, hS t ht x hx y hxy⟩

theorem main : ContractibleSpace P ∧
    ∀ m : P → P → P, Continuous (fun p : P × P => m p.1 p.2) →
      ∀ e : P, ¬ ∀ x : P, m e x = x ∧ m x e = x := by
  sorry

end OMA.S_mo_277239
