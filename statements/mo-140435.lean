import Mathlib

/-!
# MathOverflow 140435: Finding an invisible circle by drawing another line

Source: https://mathoverflow.net/questions/140435
Credit: @YevhenDiachenko0

An invisible circle of radius `r ≤ 1` lies in the plane. Two known lines `l₁, l₂` cut chords of
known lengths `d₁, d₂` with `2 > d₁ ≥ d₂ > 0`. Drawing a line reveals the chord length if the line
crosses the circle, the point of contact if it is tangent, and nothing if it misses; only after a
miss may one more line be drawn. The puzzle asks to find the centre; the post asks how to do it in
the open case `l₁ ∦ l₂`. We state the claim that this is always possible: for non-parallel `l₁, l₂`
and all such `d₁, d₂` there are lines `l₃, l₄` (the second is drawn only if `l₃` misses) whose
answers determine the centre among all circles consistent with the data.
A line is `{(x, y) | a x + b y = c}` with `(a, b) ≠ (0, 0)`.
-/

namespace OMA.S_mo_140435

/-- The line `{(x, y) | a * x + b * y = c}` in the plane, with `(a, b) ≠ (0, 0)`. -/
structure PlaneLine where
  a : ℝ
  b : ℝ
  c : ℝ
  ne : a ≠ 0 ∨ b ≠ 0

/-- What drawing a line reveals about the circle. -/
inductive Reveal
  | chord (length : ℝ)
  | touch (point : ℝ × ℝ)
  | miss

/-- Distance from the point `O` to the line `l`. -/
noncomputable def PlaneLine.distTo (l : PlaneLine) (O : ℝ × ℝ) : ℝ :=
  |l.a * O.1 + l.b * O.2 - l.c| / Real.sqrt (l.a ^ 2 + l.b ^ 2)

/-- Foot of the perpendicular from `O` to `l` (the point of contact when `l` is tangent). -/
noncomputable def PlaneLine.foot (l : PlaneLine) (O : ℝ × ℝ) : ℝ × ℝ :=
  (O.1 - (l.a * O.1 + l.b * O.2 - l.c) / (l.a ^ 2 + l.b ^ 2) * l.a,
   O.2 - (l.a * O.1 + l.b * O.2 - l.c) / (l.a ^ 2 + l.b ^ 2) * l.b)

/-- What the line `l` reveals about the circle with centre `O` and radius `r`. -/
noncomputable def reveal (l : PlaneLine) (O : ℝ × ℝ) (r : ℝ) : Reveal :=
  if l.distTo O < r then Reveal.chord (2 * Real.sqrt (r ^ 2 - l.distTo O ^ 2))
  else if l.distTo O = r then Reveal.touch (l.foot O)
  else Reveal.miss

/-- Everything learned with the strategy "draw `l₃`; if it misses, draw `l₄`". -/
noncomputable def outcome (l₃ l₄ : PlaneLine) (O : ℝ × ℝ) (r : ℝ) : Reveal × Option Reveal :=
  match reveal l₃ O r with
  | Reveal.miss => (Reveal.miss, some (reveal l₄ O r))
  | v => (v, none)

/-- The circle with centre `O` and radius `r` fits the data: `0 < r ≤ 1` and the lines `l₁, l₂`
cut chords of lengths `d₁, d₂`. -/
def Consistent (l₁ l₂ : PlaneLine) (d₁ d₂ : ℝ) (O : ℝ × ℝ) (r : ℝ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ reveal l₁ O r = Reveal.chord d₁ ∧ reveal l₂ O r = Reveal.chord d₂

theorem main : ∀ l₁ l₂ : PlaneLine, l₁.a * l₂.b - l₁.b * l₂.a ≠ 0 →
    ∀ d₁ d₂ : ℝ, d₁ < 2 → d₂ ≤ d₁ → 0 < d₂ →
    ∃ l₃ l₄ : PlaneLine, ∀ O O' : ℝ × ℝ, ∀ r r' : ℝ,
      Consistent l₁ l₂ d₁ d₂ O r → Consistent l₁ l₂ d₁ d₂ O' r' →
      outcome l₃ l₄ O r = outcome l₃ l₄ O' r' → O = O' := by
  sorry

end OMA.S_mo_140435
