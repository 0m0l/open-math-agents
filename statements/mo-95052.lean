import Mathlib

/-!
# On randomly colored random chords

Source: https://mathoverflow.net/questions/95052
Christian Hirsch (CC BY-SA). Credit: @sturdy4days

The question asks if extinction occurs almost surely. We state the negative
answer, equivalently that the event of never dying has positive measure.
We use independent fair marks as in the author's equal-probabilities example
in the comments. This case alone suffices for a negative answer to a general
almost-sure assertion. No assertion is made for all biased coins.

A cell is the intersection of finitely many closed half-planes. Their
bounding lines carry colors. Use closed black sides, so two consecutive
black edges meet, and delete when the black part is connected or empty.
This is the convention of a single black run or fewer, including
monochromatic triangles as in the discussion. Coincidences at a prescribed
vertex and tangencies have probability zero under the line law at each
finite stage. A line missing the interior leaves the cell unchanged.
-/

namespace OMA.S_mo_95052

open MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Point := ℝ × ℝ

/-- (a,b,c,color) encodes a x + b y ≤ c. True means black. -/
abbrev Wall := ℝ × ℝ × ℝ × Bool

abbrev Cell := Σ n : ℕ, Fin n → Wall

def square : Cell :=
  ⟨4, ![(1,0,1/2,false),(-1,0,1/2,false),(0,1,1/2,true),(0,-1,1/2,true)]⟩

def side (w : Wall) (x : Point) : ℝ :=
  w.1 * x.1 + w.2.1 * x.2 - w.2.2.1

def region (P : Cell) : Set Point := {x | ∀ i, side (P.2 i) x ≤ 0}

def black (P : Cell) : Set Point :=
  {x ∈ region P | ∃ i, (P.2 i).2.2.2 = true ∧ side (P.2 i) x = 0}

def alive (P : Cell) : Prop := ¬ IsPreconnected (black P)

/-- A normal angle, a signed offset, and a mark. -/
abbrev Draw := (ℝ × ℝ) × Bool

def lineWindow : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Ico 0 Real.pi ∧
    |z.2| < (|Real.cos z.1| + |Real.sin z.1|) / 2}

/-- Invariant line measure dθ dt restricted to lines meeting the square.
The half-width of the projection onto the normal is (|cos θ|+|sin θ|)/2.
Using only 0 ≤ θ < π counts each unoriented line once. -/
def lines : Measure (ℝ × ℝ) :=
  ProbabilityTheory.cond volume lineWindow

def marks : Measure Draw :=
  lines.prod (PMF.uniformOfFintype Bool).toMeasure

def wall (z : Draw) (s : ℝ) : Wall :=
  (s * Real.cos z.1.1, s * Real.sin z.1.1, s * z.1.2, z.2)

def normalCoord (x : Point) (θ : ℝ) : ℝ :=
  x.1 * Real.cos θ + x.2 * Real.sin θ

def hit (P : Cell) (z : Draw) : Prop :=
  (∃ x ∈ region P, normalCoord x z.1.1 < z.1.2) ∧
  (∃ x ∈ region P, z.1.2 < normalCoord x z.1.1)

def add (P : Cell) (w : Wall) : Cell := ⟨P.1 + 1, Fin.cons w P.2⟩

open scoped Classical in
def split (P : Cell) (z : Draw) : List Cell :=
  if hit P z then [add P (wall z 1), add P (wall z (-1))].filter (fun A => decide (alive A))
  else [P]

abbrev Stream := ℕ → Draw

/-- One draw for the whole population at each time, including draws
missing all the remaining cells. Index zero supplies the first chord. -/
def cells (ω : Stream) : ℕ → List Cell
  | 0 => [square]
  | n+1 => (cells ω n).flatMap (fun P => split P (ω n))

def live (n : ℕ) : Set Stream := {ω | cells ω n ≠ []}

/-- The theorem quantifies over the law to carry its probability instance.
The marks law has that instance since the window lies in a finite rectangle
and contains (0,1) × (-1/2,1/2). -/
def process (ν : Measure Draw) [IsProbabilityMeasure ν] : Measure Stream :=
  Measure.infinitePi (fun _ : ℕ => ν)

theorem main : ∀ (ν : Measure Draw) [IsProbabilityMeasure ν], ν = marks →
    0 < process ν (⋂ n : ℕ, live n) := by
  sorry

end
end OMA.S_mo_95052
