import Mathlib

/-!
# Counting Fox-style three-colorings of cubic graph drawings

Source: https://mathoverflow.net/questions/249137
Credit: @romechenko

The input records the three incident arcs at each vertex and crossing.
At a crossing the first arc passes over the other two. At a vertex the
three arcs are required to have distinct colors. Matrix rank counts the
linear solutions, and inclusion–exclusion excludes monochromatic vertices.
The count concerns the given drawing.
-/

namespace OMA.S_mo_249137

open scoped BigOperators

abbrev ArcTriple (a : ℕ) := Fin 3 → Fin a

abbrev Coloring (a : ℕ) := Fin a → ZMod 3

def IsColoring {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (x : Coloring a) : Prop :=
  (∀ i : Fin v, Function.Injective fun j => x (vertices i j)) ∧
  ∀ i : Fin c, let p := crossings i
    (x (p 0) = x (p 1) ∧ x (p 1) = x (p 2)) ∨
    Function.Injective (fun j => x (p j))

def unitRow {a : ℕ} (i : Fin a) : Coloring a :=
  fun j => if j = i then 1 else 0

def crossRow {a : ℕ} (p : ArcTriple a) : Coloring a :=
  unitRow (p 1) + unitRow (p 2) - 2 • unitRow (p 0)

def vertexRow {a : ℕ} (p : ArcTriple a) : Coloring a :=
  unitRow (p 0) + unitRow (p 1) + unitRow (p 2)

noncomputable def constraintRows {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (S : Finset (Fin v)) : List (Coloring a) :=
  (List.ofFn fun i => crossRow (crossings i)) ++
    (List.ofFn fun i => vertexRow (vertices i)) ++
    (S.toList.flatMap fun i =>
      let p := vertices i
      [unitRow (p 0) - unitRow (p 1), unitRow (p 0) - unitRow (p 2)])

noncomputable def constraintRank {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (S : Finset (Fin v)) : ℕ :=
  let rows := constraintRows vertices crossings S
  Matrix.rank (fun i : Fin rows.length => rows.get i : Matrix (Fin rows.length) (Fin a) (ZMod 3))

theorem main :
    ∀ (a v c : ℕ) (vertices : Fin v → ArcTriple a) (crossings : Fin c → ArcTriple a),
      (Nat.card {x : Coloring a // IsColoring vertices crossings x} : ℤ) =
        ∑ S ∈ (Finset.univ : Finset (Fin v)).powerset,
          (-1 : ℤ) ^ S.card * 3 ^ (a - constraintRank vertices crossings S) := by
  sorry

end OMA.S_mo_249137
