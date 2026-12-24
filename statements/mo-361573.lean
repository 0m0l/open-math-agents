import Mathlib

/-!
# Hanging a cube with string

Source: https://mathoverflow.net/questions/361573 (Joseph O'Rourke)
Credit: @NotAnonymous33

Q2 asks if the net of four opposite-corner geodesics prevents slipping out, and
whether three suffice. Q3 asks for a precise confinement test. We use kinematic
confinement under continuous motion, with the cube fixed as the reference frame.
An escape is a continuous motion from the given placement to arbitrarily large
separation, keeping every material length, avoiding penetration and avoiding
intersections except at the two junctions. On each compact time interval joint
continuity gives continuity in the uniform metric on the entire net, so a motion
can be subdivided into arbitrarily small nudges. There is no friction constraint
on sliding along a face. The suspension extends vertically up from the upper
junction and must remain clear. Equivalently one can fix that junction in space
and move the cube relative to it. This is a geometric test, with no assumption
that gravity alone drives the motion.

The cube is [0,1]³, with vertices 1 and 7 at (0,0,0) and (1,1,1).
Each of the six initial geodesics goes via the midpoint of an edge between
two faces. Unfolding gives a straight diagonal of a 2 by 1 rectangle.
The illustrated four use the two edges on the bottom face opposite vertex 1
and the two on the top face opposite vertex 7. We ask for a simultaneous
escape of all six. Restricting such a motion works for every choice of four
or three, including the illustrated net. This concerns Q2 and Q3, leaving
the separate optimization over arbitrary nets open.
-/

namespace OMA.S_mo_361573

abbrev Point := ℝ × ℝ × ℝ
abbrev Strand := Bool × Fin 3

def distSq (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.2.1 - q.2.1)^2 + (p.2.2 - q.2.2)^2

def exterior (p : Point) : Prop :=
  p.1 ≤ 0 ∨ 1 ≤ p.1 ∨ p.2.1 ≤ 0 ∨ 1 ≤ p.2.1 ∨ p.2.2 ≤ 0 ∨ 1 ≤ p.2.2

def above (p : Point) (h : ℝ) : Point := (p.1, p.2.1, p.2.2 + h)

def reflectXY (p : Point) : Point := (p.2.1, p.1, p.2.2)

def turn (p : Point) : Point := (1 - p.2.1, 1 - p.1, 1 - p.2.2)

noncomputable def bottom (u : ℝ) : Point :=
  if u ≤ 1 then (u, u/2, 0) else (1, u/2, u-1)

noncomputable def initial (i : Strand) (u : ℝ) : Point :=
  let p := if i.2 = 0 then bottom u
           else if i.2 = 1 then
             (if u ≤ 1 then (u, 0, u/2) else (1, u-1, u/2))
           else turn (bottom (2-u))
  if i.1 then reflectXY p else p

/-- The material coordinate runs from 0 to 2. Between any two consecutive
bends the chord length equals the coordinate difference times √5/2.
Thus every subarc keeps its length, even as bends move along the string. -/
def inelastic (f : ℝ → Point) : Prop :=
  ∃ cuts : Finset ℝ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 2 →
    (∀ b ∈ cuts, b ≤ u ∨ v ≤ b) → distSq (f u) (f v) = 5/4 * (u-v)^2

def valid (f : Strand → ℝ → Point) : Prop :=
  ∃ A B : Point, A ≠ B ∧
    (∀ i, f i 0 = A ∧ f i 2 = B ∧ inelastic (f i)) ∧
    (∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 2, exterior (f i u)) ∧
    (∀ h : ℝ, 0 < h → exterior (above B h) ∧
      ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 2, f i u ≠ above B h) ∧
    (∀ i, ∀ u ∈ Set.Ioo (0 : ℝ) 2, f i u ≠ A ∧ f i u ≠ B ∧
      ∀ j, ∀ v ∈ Set.Ioo (0 : ℝ) 2, f i u = f j v → i = j ∧ u = v)

theorem main : ∃ F : Strand → ℝ → ℝ → Point,
    (∀ i, Continuous (fun z : ℝ × ℝ => F i z.1 z.2)) ∧
    (∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 2, F i 0 u = initial i u) ∧
    (∀ t : ℝ, 0 ≤ t → valid (fun i => F i t)) ∧
    (∀ h : ℝ, ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 2,
      h < (F i t u).2.2) := by
  sorry

end OMA.S_mo_361573
