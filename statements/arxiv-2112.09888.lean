import Mathlib

/-!
# Mesh quality under longest-edge refinement

Source: https://arxiv.org/html/2112.09888v1, abstract and Sections 5 and 6.
Credit: @kent234535
This addresses the geometric nondegeneration question for REFINE, on arbitrary
marked inputs. The marked cells are ordinary triangles and use the branch in
Algorithm 4 with the permitted choice `cρ = 0`. The starting mesh consists of a square and a right isosceles triangle
sharing the upper side of the square. The square is never marked. Its collinear
boundary edges are counted separately, as in the definition of `AR^edge`.
-/

namespace OMA.S_arxiv_2112_09888

noncomputable section

abbrev Point := ℝ × ℝ

def mid (p q : Point) : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

def lengthSq (p q : Point) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

def len (p q : Point) : ℝ := Real.sqrt (lengthSq p q)

structure Triangle where
  a : Point
  b : Point
  c : Point

def Triangle.region (T : Triangle) : Set Point :=
  {p | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    p.1 = u * T.a.1 + v * T.b.1 + w * T.c.1 ∧
    p.2 = u * T.a.2 + v * T.b.2 + w * T.c.2}

def Triangle.orientedArea (T : Triangle) : ℝ :=
  (T.b.1 - T.a.1) * (T.c.2 - T.a.2) - (T.b.2 - T.a.2) * (T.c.1 - T.a.1)

def Triangle.keep (T : Triangle) : Triangle := ⟨T.a, T.c, mid T.a T.b⟩

def Triangle.park (T : Triangle) : Triangle := ⟨mid T.a T.b, T.b, T.c⟩

def square : Set Point := {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 0}

/-- A square with the given subdivision points on its top edge. Other sides are intact. -/
structure State where
  marked : Triangle
  unmarked : List Triangle
  topVertices : Set ℝ

def separated (A B : Set Point) : Prop := Disjoint (interior A) (interior B)

def regions (M : State) : List (Set Point) :=
  square :: M.marked.region :: M.unmarked.map Triangle.region

def Consecutive (S : Set ℝ) (x y : ℝ) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x < y ∧ ∀ z ∈ S, x < z → y ≤ z

def covered (M : State) : Set Point :=
  square ∪ {p | p ∈ M.marked.region ∨ ∃ T ∈ M.unmarked, p ∈ T.region}

def starting : State := ⟨⟨(0, 0), (2, 0), (1, 1)⟩, [], {0, 2}⟩

/-- The two kinds of interfaces cut in this example. The line `x = y` is the
supporting line of the original left exterior edge above the square. -/
inductive CutLocation (M : State) : Prop
  | top (ha : M.marked.a.2 = 0) (hb : M.marked.b.2 = 0)
      (hgap : Consecutive M.topVertices M.marked.a.1 M.marked.b.1) : CutLocation M
  | exterior (ha : M.marked.a.1 = M.marked.a.2) (hb : M.marked.b.1 = M.marked.b.2)
      (hheight : 0 < (mid M.marked.a M.marked.b).2) : CutLocation M

def meshAfterCut (M : State) : State := by
  classical
  exact ⟨M.marked.keep, M.marked.park :: M.unmarked,
    if (mid M.marked.a M.marked.b).2 = 0 then
      insert (mid M.marked.a M.marked.b).1 M.topVertices else M.topVertices⟩

/-- Longest-edge bisection of the marked triangle, with the midpoint added to
an adjacent retained polygon if it lies in the interior of its top edge. -/
def Step (M N : State) : Prop :=
  M.marked.orientedArea ≠ 0 ∧
  len M.marked.a M.marked.c < len M.marked.a M.marked.b ∧
  len M.marked.b M.marked.c < len M.marked.a M.marked.b ∧
  (∀ T ∈ M.unmarked, mid M.marked.a M.marked.b ∉ T.region) ∧
  CutLocation M ∧ N = meshAfterCut M

/-- The adjacent-edge ratio at the upper left corner of the retained square. -/
def cornerRatio (x : ℝ) : ℝ :=
  max (len (0, -2) (0, 0)) (len (0, 0) (x, 0)) /
    min (len (0, -2) (0, 0)) (len (0, 0) (x, 0))

theorem main : ∀ B : ℝ, ∃ M : State, ∃ x : ℝ,
    Relation.ReflTransGen Step starting M ∧ covered M = covered starting ∧
    (regions M).Pairwise separated ∧ Consecutive M.topVertices 0 x ∧ B < cornerRatio x := by
  sorry

end

end OMA.S_arxiv_2112_09888
