import Mathlib

/-!
# Square-and-equilateral-triangle aperiodic tiling with at most four prototiles

Source: https://mathoverflow.net/questions/431180
Question by H. A. Helfgott (CC BY-SA). Credit: @sturdy4days

We give constructions for all four requests. As in the linked example and
the proposed patches in the discussion, use combinatorial substitution.
The substituted edge can be a broken path. We do not require a dissection
of a homothetic copy with straight boundary. An oriented occurrence of a
prototile may be turned, and the kinds can carry markings. Aperiodicity
holds even after erasing all marks. We make no claim that arbitrary
arrangements of the same shapes are forced to be nonperiodic.

In the chart F the integer grid gives the sides of the parallelograms.
The bits x,y index their two side vectors. They have unit lengths, and
the dot product is zero for equal bits and ±1/2 otherwise. With tri off
keep the rhombi. With tri on split them along the unit diagonal. The
Boolean h chooses the half in the latter case. The chart is bijective on
the entire real plane and affine on each closed cell. Its coordinate
pairs are Cartesian, with Euclidean length specified by sqLen.

The parameter six chooses four or six marked types. The entries of paint
are taken in order h=false, then h=true if split. With four types, the two
triangles of a rhombus are half turns of one kind. With six, distinguish
the two halves or, for intact rhombi, distinguish the two half-blocks of
columns. Balanced prescribes exact type counts in every aligned block, so
each kind has positive frequency, equal within each shape.

Substitute the horizontal and vertical words simultaneously. A full
parent cell gives the 12 by 12 array of child cells, with cuts and marks
as above. In a split parent, owner assigns whole child cells to its two
halves in complementary staircases. HalfTurn verifies that turning a
triangle through pi turns its replacement with it in the four-type rule.
Once a whole child cell has been taken, all its descendants are taken.
Generates asks that the iterates from every single starting tile contain
every central square window of the final array, with its cuts and marks.
The two occurrences of a vector pair give translated geometric patches
because the edge steps depend only on the bits.

VertexFree rules out translations on the unmarked vertices. ShiftFree
also excludes arbitrarily large windows with any fixed nonzero index
period. The horizontal and vertical grid edges can be recognized from
their directions, since no added diagonal has a grid direction.
-/

namespace OMA.S_mo_431180

/-- The substitution word is F T x (!x) T F F T (!x) x T F. -/
def letter (x : Bool) (r : ℕ) : Bool :=
  match r with
  | 2 | 9 => x
  | 3 | 8 => !x
  | 1 | 4 | 7 | 10 => true
  | _ => false

def Fixed (w : ℤ → Bool) : Prop :=
  ∀ i : ℤ, w i = letter (w (i / 12)) (i % 12).toNat

def NoRep (w : ℤ → Bool) : Prop :=
  ∀ p : ℤ, p ≠ 0 → ∃ n : ℕ, ∀ i : ℤ, ∃ j : ℤ, i ≤ j ∧ j ≤ i + n ∧ w (j+p) ≠ w j

abbrev P2 := ℝ × ℝ

noncomputable def slope (b : Bool) : ℝ := if b then 1 else -1
noncomputable def t : ℝ := 2 - Real.sqrt 3
noncomputable def c : ℝ := (Real.sqrt 6 + Real.sqrt 2) / 4
noncomputable def axis (b : Bool) : P2 := (c, c*t*slope b)
noncomputable def rise (b : Bool) : P2 := (-(c*t*slope b), c)

def Realizes (w : ℤ → Bool) (F : P2 → P2) : Prop :=
  Function.Bijective F ∧ ∀ (i j : ℤ) (x y : ℝ),
    x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
    F (i+x,j+y) = F (i,j) + x • axis (w i) + y • rise (w j)


noncomputable def sqLen (v : P2) : ℝ := v.1^2 + v.2^2

noncomputable def diag (x y : Bool) : P2 :=
  if x then axis x - rise y else axis x + rise y

def Shapes : Prop := ∀ x y : Bool,
  sqLen (axis x) = 1 ∧ sqLen (rise y) = 1 ∧
  (axis x).1 * (rise y).2 - (axis x).2 * (rise y).1 > 0 ∧
  (axis x).1 * (rise y).1 + (axis x).2 * (rise y).2 =
    (if x = y then 0 else if x then 1/2 else -(1/2)) ∧
  (x ≠ y → sqLen (diag x y) = 1 ∧ ∀ b, diag x y ≠ axis b ∧ diag x y ≠ rise b ∧
    -diag x y ≠ axis b ∧ -diag x y ≠ rise b)

def piece (tri x y h : Bool) (u v : ℝ) : Prop :=
  if tri = true ∧ x ≠ y then
    if x then (if h then 1 ≤ u+v else u+v ≤ 1)
    else (if h then v ≤ u else u ≤ v)
  else h = false

def strictPiece (tri x y h : Bool) (u v : ℝ) : Prop :=
  if tri = true ∧ x ≠ y then
    if x then (if h then 1 < u+v else u+v < 1)
    else (if h then v < u else u < v)
  else h = false

def TileAt (strict tri : Bool) (w : ℤ → Bool) (F : P2 → P2) (i j : ℤ)
    (h : Bool) (z : P2) : Prop :=
  ∃ u v : ℝ, (if strict then
    u ∈ Set.Ioo (0:ℝ) 1 ∧ v ∈ Set.Ioo (0:ℝ) 1 ∧ strictPiece tri (w i) (w j) h u v
  else u ∈ Set.Icc (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧ piece tri (w i) (w j) h u v) ∧
  z = F (i+u,j+v)

def Tiling (tri : Bool) (w : ℤ → Bool) (F : P2 → P2) : Prop :=
  (∀ z, ∃ i j h, TileAt false tri w F i j h z) ∧
  ∀ z i j h i' j' h', TileAt true tri w F i j h z → TileAt true tri w F i' j' h' z →
    i=i' ∧ j=j' ∧ h=h'

def ShiftFree (F : P2 → P2) : Prop :=
  ∀ p q : ℤ, p ≠ 0 ∨ q ≠ 0 → ∃ n : ℕ, ∀ (i j : ℤ) (v : P2),
    ¬∀ x y : ℕ, x ≤ n → y ≤ n →
        F (↑(i+p+(x:ℤ)),↑(j+q+(y:ℤ))) = F (↑(i+(x:ℤ)),↑(j+(y:ℤ))) + v

def Skeleton (F : P2 → P2) (z u : P2) : Prop :=
  ∃ i j : ℤ, z = F (i,j) ∧ (u = F (↑(i+1),j) ∨ u = F (i,↑(j+1)))

def NoTranslation (F : P2 → P2) : Prop :=
  ∀ v : P2, (∀ z u, Skeleton F z u → Skeleton F (z+v) (u+v)) → v = 0

def VertexFree (F : P2 → P2) : Prop :=
  ∀ v : P2, (∀ i j : ℤ, ∃ k l : ℤ, F (i,j) + v = F (k,l)) → v = 0

abbrev Mark := Bool × Bool × Bool

def paint (tri six x y : Bool) (r : ℕ) : List Mark :=
  if x=y then [(x,y,false)] else if tri then [(x,y,false),(x,y,six)]
  else [(x,y,six && decide (6 ≤ r))]

def palette (six : Bool) : Finset Mark :=
  Finset.univ.filter (fun m => m.2.2 = false ∨ six = true ∧ m.1 ≠ m.2.1)

def quota (tri six : Bool) (m : Mark) : ℕ :=
  if m ∉ palette six then 0 else if m.1 = m.2.1 then 36
  else (if tri then 72 else 36) / (if six then 2 else 1)

def Balanced (tri six : Bool) (w : ℤ → Bool) : Prop :=
  (palette six).card = (if six then 6 else 4) ∧ ∀ (i j : ℤ) (m : Mark),
    (∑ r ∈ Finset.range 12, ∑ s ∈ Finset.range 12,
      (paint tri six (w (12*i+r)) (w (12*j+s)) r).count m) = quota tri six m

/-- Read a column of the n-fold substituted word, counting from zero. -/
def readBit : ℕ → Bool → ℤ → Bool
  | 0, b, _ => b
  | n+1, b, i => letter (readBit n b (i/12)) (i%12).toNat

def available (tri x y h : Bool) : Prop :=
  h = false ∨ tri = true ∧ x ≠ y

/-- Divide a substituted rhombus along a staircase. Cells on the
combinatorial diagonal go to opposite halves under a half turn. -/
def upperSide (x : Bool) (r s : ℤ) : Bool :=
  if x then decide (11 < r+s ∨ r+s = 11 ∧ 6 ≤ r)
  else decide (s < r ∨ s = r ∧ 6 ≤ r)

def owner (tri x y : Bool) (r s : ℤ) : Bool :=
  if tri = true ∧ x ≠ y then upperSide x r s else false

def HalfTurn : Prop :=
  (∀ (x : Bool) (i : Fin 12), letter x (11-i.val) = letter x i.val) ∧
  ∀ (x : Bool) (i j : Fin 12),
    upperSide x (11-i.val : ℤ) (11-j.val : ℤ) = !(upperSide x i.val j.val)

/-- Each cell of the first replacement gets the full block of descendants
of that cell. In the split case each of the two halves of that cell
is then replaced according to the same rule. -/
def descendant (tri x y h : Bool) (n : ℕ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ i < 12^(n+1) ∧ 0 ≤ j ∧ j < 12^(n+1) ∧
  owner tri x y (i / 12^n) (j / 12^n) = h

def Generates (tri six : Bool) (w : ℤ → Bool) : Prop :=
  ∀ x y h : Bool, available tri x y h → ∀ N : ℕ, ∃ n : ℕ, ∃ A B : ℤ,
    ∀ i j : ℤ, -(N : ℤ) ≤ i → i ≤ N → -(N : ℤ) ≤ j → j ≤ N →
      descendant tri x y h n (A+i) (B+j) ∧
      readBit (n+1) x (A+i) = w i ∧ readBit (n+1) y (B+j) = w j ∧
      paint tri six (readBit (n+1) x (A+i)) (readBit (n+1) y (B+j)) ((A+i)%12).toNat =
        paint tri six (w i) (w j) (i%12).toNat

theorem main :
    Shapes ∧ HalfTurn ∧
    ∃ (w : ℤ → Bool) (F : P2 → P2),
      Fixed w ∧ NoRep w ∧ Realizes w F ∧
      ShiftFree F ∧ NoTranslation F ∧ VertexFree F ∧
      ∀ tri : Bool, Tiling tri w F ∧
        ∀ six : Bool, Generates tri six w ∧ Balanced tri six w := by
  sorry

end OMA.S_mo_431180

