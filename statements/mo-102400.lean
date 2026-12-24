import Mathlib

/-!
# An explicit Hurwitz transformation for the three-variable cubic

Source: https://mathoverflow.net/questions/102400

The question asks for examples of computations with Hurwitz moves on ordered
distinguished bases of vanishing cycles. Its specific example asks for a sequence
of standard Hurwitz generators and inverses taking the standard diagram of
(T(3,3,3)) to the Sebastiani–Thom diagram of (x^3+y^3+z^3).

We state this computation on the two ordered integral intersection matrices.
For the first matrix we use the numbering of Brieskorn's Figure 8 for (T_{pqr})
(the last vertex of (S_{pqr}) is omitted), at (p=q=r=3).
For the second we use Gabrielov's lexicographic order on the cube vertices.
The diagonal is −2, a solid edge contributes +1, and a dashed edge contributes −1.

Diagram sources:
* https://webhomes.maths.ed.ac.uk/~v1ranick/papers/brieskorn10.pdf (p. 74, Figure 8)
* https://www.math.purdue.edu/~gabriea/IntersectionMatrices.pdf (p. 189, Corollary 4)
-/

namespace OMA.S_mo_102400

abbrev Diagram := Matrix (Fin 8) (Fin 8) ℤ

/-- Three legs, each with two vertices, followed by the two central vertices.
In zero-based order the legs are (0,1), (2,3), (4,5). The inner vertices
0, 2 and 4 are joined to both central vertices 6 and 7. -/
def triangleDiagram : Diagram := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  if a = b ∨ (a = 6 ∧ b = 7) then -2
  else if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5) ∨
      ((a = 0 ∨ a = 2 ∨ a = 4) ∧ 6 ≤ b) then 1
  else 0

/-- Binary labels give the lexicographic order on the cube. Two distinct
vertices are joined precisely when the smaller label's bits form a subset
of the larger label's bits. A two-bit difference gives a dashed edge. -/
def cubeDiagram : Diagram := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  if a = b then -2
  else if a &&& b = a then
    let changed := a ^^^ b
    if changed = 3 ∨ changed = 5 ∨ changed = 6 then -1 else 1
  else 0

/-- A move selects adjacent positions. True selects the generator, and false
selects its inverse. On basis vectors (u,v) with pairing c, the changes
are (v,u+c•v) and (v+c•u,u), respectively. The formula applies the basis
change to each argument of the intersection pairing. -/
def hurwitz (A : Diagram) (move : Fin 7 × Bool) : Diagram :=
  let a := move.1.castSucc
  let b := move.1.succ
  let swap := Equiv.swap a b
  let r := if move.2 then b else a
  let c := A a b
  fun i j =>
    let x := swap i
    let y := swap j
    if i = r then
      if j = r then A x y + c * A r y + c * A x r + c * c * A r r
      else A x y + c * A r y
    else if j = r then A x y + c * A x r
    else A x y

theorem main : ∃ moves : List (Fin 7 × Bool),
    moves.foldl hurwitz triangleDiagram = cubeDiagram := by
  sorry

end OMA.S_mo_102400
