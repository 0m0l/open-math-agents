import Mathlib

namespace OMA.S_mo_406391
namespace RulerCompass

abbrev Point := ℝ × ℝ
abbrev Curve := Set Point
abbrev Diagram := Set Curve

def line (p q : Point) : Curve :=
  {x | (x.1 - p.1) * (q.2 - p.2) = (x.2 - p.2) * (q.1 - p.1)}

def sqDist (p q : Point) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

def circle (p q : Point) : Curve := {x | sqDist x p = sqDist q p}

def draw (a : Point × Point) : Diagram :=
  {line a.1 a.2, circle a.1 a.2, circle a.2 a.1}

-- Extensional equality excludes the intersection of a curve with itself.
def marked (D : Diagram) : Set Point :=
  {(0, 0), (0, 1)} ∪ {x | ∃ c ∈ D, ∃ d ∈ D, c ≠ d ∧ x ∈ c ∧ x ∈ d}

def choices (D : Diagram) : Set (Point × Point) :=
  {a | a.1 ∈ marked D ∧ a.2 ∈ marked D ∧ a.1 ≠ a.2}

def full : ℕ → Diagram
  | 0 => ∅
  | n + 1 => full n ∪ ⋃ a ∈ choices (full n), draw a

-- On every reachable diagram the sum is finite. Ordered sampling gives
-- equal weights to the two orientations of each unordered pair.
noncomputable def hit (p : Point) : ℕ → Diagram → ℝ
  | 0, D => by classical exact if p ∈ marked D then 1 else 0
  | n + 1, D =>
      (∑ᶠ a ∈ choices D, hit p n (D ∪ draw a)) / (choices D).ncard

end RulerCompass

open RulerCompass Filter

-- The full construction is a countable union of finite stages, so
-- probability one for each point is equivalent to simultaneous coverage.
theorem main : ∀ p ∈ ⋃ n, marked (full n),
    Tendsto (fun n => hit p n ∅) atTop (nhds 1) := by sorry

end OMA.S_mo_406391
