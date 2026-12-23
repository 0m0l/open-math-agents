import Mathlib.Analysis.Convex.PathConnected

/-!
# Between Cover and Partition

Source: https://mathoverflow.net/questions/138136 (Erel Segal-Halevi).
Credit: @siduo2026huo-dotcom
The source asks for the optimum and for a way to find an optimal cover. It gives
no general closed formula or time bound. We ask for a uniform exact algorithm
returning a cover which attains the minimum. Input coordinates can be arbitrary
reals, so the algorithm uses exact real arithmetic and comparisons.

We present a rectilinear polygonal region by a finite rectangular decomposition.
Its interior is connected and is locally connected through every boundary point
in arbitrarily small balls (excluding a pinch where only two corners meet).
Holes are allowed. As usual for closed tiles, different parts may share boundary.
The source does not explicitly require connected parts. We take a part to be a
nonempty group of squares, with different groups having disjoint interiors.
-/
namespace OMA.S_mo_138136

abbrev Point := ℝ × ℝ

structure Rect where
  left : ℝ
  bottom : ℝ
  right : ℝ
  top : ℝ

def Rect.region (r : Rect) : Set Point :=
  Set.Icc r.left r.right ×ˢ Set.Icc r.bottom r.top

def region (rs : List Rect) : Set Point := {p | ∃ r ∈ rs, p ∈ r.region}

def Polygon (rs : List Rect) : Prop :=
  (∀ r ∈ rs, r.left < r.right ∧ r.bottom < r.top) ∧
  IsConnected (interior (region rs)) ∧
  ∀ p ∈ region rs, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ IsConnected (Metric.ball p δ ∩ interior (region rs))

structure Tile where
  group : ℕ
  x : ℝ
  y : ℝ
  side : ℝ

def Tile.region (s : Tile) : Set Point :=
  Set.Icc s.x (s.x + s.side) ×ˢ Set.Icc s.y (s.y + s.side)

def part (ts : List Tile) (g : ℕ) : Set Point :=
  {p | ∃ s ∈ ts, s.group = g ∧ p ∈ s.region}

def Covers (rs : List Rect) (k : ℕ) (ts : List Tile) : Prop :=
  (∀ s ∈ ts, s.group < k ∧ 0 < s.side) ∧
  (∀ g < k, ∃ s ∈ ts, s.group = g) ∧
  (∀ g < k, ∀ h < k, g ≠ h → Disjoint (interior (part ts g)) (interior (part ts h))) ∧
  region rs = {p | ∃ s ∈ ts, p ∈ s.region}

/- A finite program acts on numbered stacks of reals. On halt, stack zero is
its output. Instructions can move data, perform field arithmetic, and branch
on exact comparisons. A missing instruction or an empty operand fails. -/
inductive Op where
  | push (s : ℕ) (q : ℚ)
  | copy (src dst : ℕ)
  | pop (s : ℕ)
  | add (a b dst : ℕ)
  | sub (a b dst : ℕ)
  | mul (a b dst : ℕ)
  | div (a b dst : ℕ)
  | jump (pc : ℕ)
  | ifLE (a b yes no : ℕ)
  | halt

abbrev Stacks := ℕ → List ℝ

def put (st : Stacks) (s : ℕ) (x : ℝ) : Stacks := Function.update st s (x :: st s)

noncomputable def run (prog : List Op) : ℕ → ℕ → Stacks → Option (List ℝ)
  | 0, _, _ => none
  | fuel + 1, pc, st => do
    let op ← prog[pc]?
    let next := run prog fuel (pc + 1)
    let arg (s : ℕ) := (st s).head?
    let bin (f : ℝ → ℝ → ℝ) (a b dst : ℕ) := do
      let x ← arg a
      let y ← arg b
      next (put st dst (f x y))
    match op with
    | .push s q => next (put st s q)
    | .copy a b => do let x ← arg a; next (put st b x)
    | .pop s => match st s with
      | [] => none
      | _ :: xs => next (Function.update st s xs)
    | .add a b d => bin (· + ·) a b d
    | .sub a b d => bin (· - ·) a b d
    | .mul a b d => bin (· * ·) a b d
    | .div a b d => do
      let y ← arg b
      if y = 0 then none else bin (· / ·) a b d
    | .jump j => run prog fuel j st
    | .ifLE a b yes no => do
      let x ← arg a
      let y ← arg b
      run prog fuel (if x ≤ y then yes else no) st
    | .halt => some (st 0)

def input (rs : List Rect) (k : ℕ) : List ℝ :=
  (k : ℝ) :: (rs.length : ℝ) :: rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top])

def output (ts : List Tile) : List ℝ :=
  ts.flatMap (fun s => [(s.group : ℝ), s.x, s.y, s.side])

/-- Find an optimal k-part-cover for every input polygon and every positive k.
The length of the returned list is the minimum over *all* real-coordinate covers. -/
theorem main : ∃ prog : List Op, ∀ (rs : List Rect) (k : ℕ), Polygon rs → 0 < k →
    ∃ (ts : List Tile) (fuel : ℕ),
      run prog fuel 0 (Function.update (fun _ => []) 0 (input rs k)) = some (output ts) ∧
      Covers rs k ts ∧ IsLeast {n : ℕ | ∃ us : List Tile, Covers rs k us ∧ us.length = n} ts.length := by
  sorry

end OMA.S_mo_138136