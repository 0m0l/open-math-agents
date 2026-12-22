import Mathlib

/-!
# A365970: Unimodality for tetrahedral–octahedral polyforms

Source: https://oeis.org/A365970
Coordinate model: https://oeis.org/A365970/a365970.txt
Credit: @retiredrats

The centers, face adjacencies, and symmetries below use the model in the
OEIS-linked generator. Column k starts at row k. On antidiagonal s the row and
column indices sum to s, with only entries in the triangle included.
-/

namespace OMA.S_oeis_a365970

abbrev Point := Fin 3 → ℤ

inductive Cell
  | oct (center : Point)
  | tet (center : Point) (right : Bool)
  deriving DecidableEq

/-- An octahedron and a tetrahedron share a face according to the three signs
of the displacement from the center of the octahedron. -/
def sharesOctFace (x y : Point) (right : Bool) : Prop :=
  (∀ i, |y i - x i| = 1) ∧ (∏ i : Fin 3, (y i - x i)) = if right then 1 else -1

def adjacent : Cell → Cell → Prop
  | .oct x, .tet y right => sharesOctFace x y right
  | .tet y right, .oct x => sharesOctFace x y right
  | _, _ => False

/-- A finite set is face-connected if its cells can be joined by face steps within it. -/
def connected (P : Finset Cell) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P,
    Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ adjacent a b) x y

def isOct : Cell → Bool
  | .oct _ => true
  | .tet _ _ => false

/-- Translate, permute the coordinate axes, and independently reverse their signs.
An odd number of sign reversals swaps the two tetrahedron orientations. -/
def move (offset : Point) (perm : Equiv.Perm (Fin 3)) (flip : Fin 3 → Bool) :
    Cell → Cell :=
  let center := fun (x : Point) i =>
    offset i + if flip i then -(x (perm i)) else x (perm i)
  let swap := Odd (Finset.univ.filter (fun i => flip i)).card
  fun c => match c with
    | .oct x => .oct (center x)
    | .tet x right => .tet (center x) (if swap then !right else right)

/-- A free polyform is represented by its entire orbit under the lattice symmetries. -/
def orbit (P : Finset Cell) : Set (Finset Cell) :=
  {Q | ∃ offset perm flip, Q = P.image (move offset perm flip)}

noncomputable def T (n k : ℕ) : ℕ∞ :=
  (orbit '' {P : Finset Cell | P.card = n ∧ (P.filter fun c => isOct c).card = k ∧ connected P}).encard

def Unimodal {ι : Type*} [Preorder ι] (f : ι → ℕ∞) : Prop :=
  ∃ peak : ι, MonotoneOn f (Set.Iic peak) ∧ AntitoneOn f (Set.Ici peak)

theorem main :
    (∀ k : ℕ, Unimodal (fun j : ℕ => T (k + j) k)) ∧
    (∀ s : ℕ, Unimodal (fun j : Fin (s / 2 + 1) => T (s - j.val) j.val)) := by
  sorry

end OMA.S_oeis_a365970
