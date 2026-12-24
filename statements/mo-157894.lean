import Mathlib

/-!
# Orientable genus of the complete four-partite graph K(m,2,2,2)

Source: https://mathoverflow.net/questions/157894 (lang, 2014).
Lean statement: @TinyTigerPan.

We express the minimum orientable genus by cellular rotation systems of this connected graph.
The cycles of the vertex rotation are exactly the outgoing darts of individual vertices.
Reversing a dart and taking the next outgoing dart traces a face. There are m+6 vertices
and 6m+12 edges, so Euler's formula determines the genus of each rotation system.

The proposed values for m = 0,1,2,3,4,5 are 0,1,1,2,3,3. For m ≥ 6 the graph lies between
the complete bipartite graph K(m,6) and the join of an independent m-set with K6, both of
orientable genus m-2 (Ellingham and Stephens, doi:10.1016/j.disc.2007.12.098).
-/

namespace OMA.S_mo_157894

abbrev Vertex (m : ℕ) := Fin m ⊕ Fin 6

def part {m : ℕ} : Vertex m → ℕ
  | .inl _ => 0
  | .inr v => 1 + v.val / 2

/-- An oriented edge joins vertices in distinct parts. -/
abbrev Dart (m : ℕ) := {e : Vertex m × Vertex m // part e.1 ≠ part e.2}

def reverse (m : ℕ) : Equiv.Perm (Dart m) where
  toFun d := ⟨d.val.swap, Ne.symm d.property⟩
  invFun d := ⟨d.val.swap, Ne.symm d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def realizes (m g : ℕ) : Prop :=
  ∃ rot : Equiv.Perm (Dart m),
    (∀ d e : Dart m, rot.SameCycle d e ↔ d.val.1 = e.val.1) ∧
    let face := (reverse m).trans rot
    m + 6 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid face)) + 2*g = 2 + (6*m + 12)

theorem main : ∀ m : ℕ, IsLeast {g : ℕ | realizes m g}
    (match m with
     | 0 => 0
     | 1 | 2 => 1
     | 3 => 2
     | 4 => 3
     | _ => m - 2) := by
  sorry

end OMA.S_mo_157894
