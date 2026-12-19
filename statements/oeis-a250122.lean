import Mathlib
/-! # A250122: Coordination sequence for planar net 3.12.12.
Source: OEIS A250122
The 3.12.12 net is the truncation of the hexagonal tiling, with each vertex
represented by a half-edge. Distinct half-edges are adjacent if they share
a tiling vertex or lie on the same tiling edge.
At each distance from the chosen origin, the coordination number equals the
number of elements of that word length in the presented group, with letters
S, T, and T⁻¹. The listed terms start at distance zero. -/
namespace OMA.S_oeis_a250122

def tilingEdge (u v : ℤ × ℤ × Bool × Fin 3) : Prop :=
  u.2.2.1 = false ∧ v.2.2.1 = true ∧ u.2.2.2 = v.2.2.2 ∧
    v.1 = u.1 + (if u.2.2.2 = 1 then 1 else 0) ∧
    v.2.1 = u.2.1 + (if u.2.2.2 = 2 then 1 else 0)

def truncatedTiling : SimpleGraph (ℤ × ℤ × Bool × Fin 3) :=
  SimpleGraph.fromRel fun u v =>
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1) ∨ tilingEdge u v

theorem main :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    let rels : Set (FreeGroup (Fin 2)) := {a ^ 2, b ^ 3, (a * b) ^ 6}
    let s := QuotientGroup.mk' (Subgroup.normalClosure rels) a
    let t := QuotientGroup.mk' (Subgroup.normalClosure rels) b
    let generators : Set (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure rels) :=
      {s, t, t⁻¹}
    let origin : ℤ × ℤ × Bool × Fin 3 := (0, 0, false, 0)
    let coordination := fun n : ℕ =>
      Set.ncard {v | IsLeast
        {m : ℕ | ∃ w : truncatedTiling.Walk origin v, w.length = m} n}
    let terms : List ℕ :=
      [1, 3, 4, 6, 8, 12, 14, 15, 18, 21, 22, 24, 28, 30, 30, 33, 38, 39,
        38, 42, 48, 48, 46, 51, 58, 57, 54, 60, 68, 66, 62, 69, 78, 75, 70,
        78, 88, 84, 78, 87, 98, 93, 86, 96, 108, 102, 94, 105, 118, 111,
        102, 114, 128, 120, 110, 123, 138, 129]
    (∀ n : ℕ, coordination n =
      Set.ncard {g : FreeGroup (Fin 2) ⧸ Subgroup.normalClosure rels | IsLeast
        {m : ℕ | ∃ w : List (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure rels),
          w.length = m ∧ (∀ x ∈ w, x ∈ generators) ∧ w.prod = g} n}) ∧
    (∀ i : Fin terms.length, coordination i.val = terms.get i) := by
  sorry

end OMA.S_oeis_a250122