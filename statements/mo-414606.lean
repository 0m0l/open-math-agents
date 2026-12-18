import Mathlib

/-!
# Yamanouchi ribbon tableaux

Source: https://mathoverflow.net/questions/414606/yamanouchi-ribbon-tableaux

Let `λ` have empty `n`-core and `n`-quotient `(λ⁽¹⁾, …, λ⁽ⁿ⁾)`, with `n ≥ 1`.
Is the coefficient of `s_γ` in `∏ᵢ s_{λ⁽ⁱ⁾}` the number of semistandard
`n`-ribbon tableaux of shape `λ` and content `γ` with Yamanouchi column word?

We use the column word extending Carré and Leclerc's rule, as defined for all
ribbon lengths in Wildon, *A Generalized SXP Rule Proved by Bijections and
Involutions*, section 6 (https://doi.org/10.1007/s00026-018-0409-x).
In English coordinates it reads columns left to right, bottom to top, and
records each ribbon on its first occurrence. The Yamanouchi test is on suffixes.

A nonempty list of quotient partitions specifies the ribbon length and, on an
abacus with equally many beads on each runner in the initial position, the
unique shape with that quotient and empty core. The Littlewood quotient model
represents a semistandard ribbon tableau by one semistandard tableau per
runner. To recover its ribbons, add the quotient boxes in order of label and
then increasing head diagonal. The move for each box advances one bead by
one place on its runner. Rows, columns, runners and labels are zero-based.

The claim is expressed as a Schur expansion in every finite alphabet. Schur
polynomials are evaluated by their semistandard tableau generating formula.
All integer evaluations in every alphabet determine the symmetric function.
-/

namespace OMA.S_mo_414606

abbrev Cell := ℕ × ℕ
abbrev Filling := List (Cell × ℕ)

def isPartition (p : List ℕ) : Bool :=
  p.all (fun a => decide (0 < a)) &&
    (p.zip p.tail).all (fun (a, b) => decide (b ≤ a))

def cells (p : List ℕ) : List Cell :=
  p.zipIdx.flatMap fun (width, row) => (List.range width).map fun col => (row, col)

def words (alphabet : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | length + 1 =>
      (List.range alphabet).flatMap fun a => (words alphabet length).map (a :: ·)

def semistandard (t : Filling) : Bool :=
  t.all fun ((r, c), a) =>
    t.all fun ((s, d), b) =>
      (!(r == s && c + 1 == d) || decide (a ≤ b)) &&
      (!(r + 1 == s && c == d) || decide (a < b))

def fillings (alphabet : ℕ) (shape : List ℕ) : List Filling :=
  let boxes := cells shape
  ((words alphabet boxes.length).map (boxes.zip ·)).filter semistandard

def tupleFillings (alphabet : ℕ) : List (List ℕ) → List (List Filling)
  | [] => [[]]
  | p :: ps =>
      let tails := tupleFillings alphabet ps
      (fillings alphabet p).flatMap fun t => tails.map (t :: ·)

def schurValue (alphabet : ℕ) (x : ℕ → ℤ) (p : List ℕ) : ℤ :=
  ((fillings alphabet p).map fun t => (t.map fun (_, a) => x a).prod).sum

def compositions : ℕ → ℕ → List (List ℕ)
  | 0, degree => if degree = 0 then [[]] else []
  | fuel + 1, degree =>
      if degree = 0 then [[]]
      else (List.range degree).flatMap fun i =>
        (compositions fuel (degree - (i + 1))).map ((i + 1) :: ·)

def partitions (degree : ℕ) : List (List ℕ) :=
  (compositions degree degree).filter isPartition

def degree (quot : List (List ℕ)) : ℕ :=
  (quot.map List.sum).sum

def insertSorted {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertSorted le a bs

def sortBy {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  xs.foldr (insertSorted le) []

/-- Recover the diagram from a finite beta set with one bead per padded row. -/
def beadDiagram (beads : List ℕ) : List Cell :=
  cells (((sortBy (fun a b => decide (b ≤ a)) beads).zipIdx).map
    fun (bead, row) => bead + row + 1 - beads.length)

/-- Compare cells in the order used to scan the columns. -/
def columnLE (a b : Cell) : Bool :=
  decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ b.1 ≤ a.1))

/-- Each standardization step adds the cells of one ribbon. -/
def placeRibbon (n : ℕ) (state : List ℕ × List (Cell × ℕ))
    (step : ℕ × ℕ) : List ℕ × List (Cell × ℕ) :=
  let (label, target) := step
  let old := beadDiagram state.1
  let beads := target :: state.1.erase (target - n)
  let ribbon := (beadDiagram beads).filter fun box => !old.contains box
  match sortBy columnLE ribbon with
  | [] => (beads, state.2)
  | first :: _ => (beads, (first, label) :: state.2)

/-- Reverse-index abacus rows so the position of a head is nonnegative. -/
def ribbonSteps (n depth : ℕ) (ts : List Filling) : List (ℕ × ℕ) :=
  let steps := ts.zipIdx.flatMap fun (t, runner) =>
    t.map fun ((row, col), label) => (label, n * (depth + col - row) + runner)
  sortBy (fun (a b : ℕ × ℕ) => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) steps

def columnWord (quot : List (List ℕ)) (ts : List Filling) : List ℕ :=
  let n := quot.length
  let depth := degree quot + 1
  let placed := (ribbonSteps n depth ts).foldl (placeRibbon n) (List.range (n * depth), [])
  (sortBy (fun (a b : Cell × ℕ) => columnLE a.1 b.1) placed.2).map Prod.snd

def yamanouchi (alphabet : ℕ) (word : List ℕ) : Bool :=
  (List.range (word.length + 1)).all fun i =>
    let suffix := word.drop i
    (List.range alphabet).all fun a => decide (suffix.count (a + 1) ≤ suffix.count a)

def ribbonCount (quot : List (List ℕ)) (content : List ℕ) : ℕ :=
  let alphabet := content.length
  ((tupleFillings alphabet quot).filter fun ts =>
    let word := columnWord quot ts
    ((List.range alphabet).map (fun a => word.count a)) == content &&
      yamanouchi alphabet word).length

theorem main :
    ∀ (quot : List (List ℕ)), quot ≠ [] → quot.all isPartition = true →
    ∀ (alphabet : ℕ) (x : ℕ → ℤ),
    (quot.map (schurValue alphabet x)).prod =
      ((partitions (degree quot)).map fun content =>
        (ribbonCount quot content : ℤ) * schurValue alphabet x content).sum := by
  sorry

end OMA.S_mo_414606
