import Mathlib

/-!
# Guards versus independent witnesses in orthogonal polygons

Source: MathOverflow question 134753, https://mathoverflow.net/questions/134753

For a simple polygon `P` (a closed region bounded by a simple closed polygonal curve), a guard set
is a set of points of `P` such that every point of `P` is joined to some guard by a segment lying
in `P`, and `G(P)` is the least size of a guard set. A set of points of `P` is a set of independent
witnesses if their visibility regions are pairwise disjoint, and `W(P)` is the largest size of such
a set. Clearly `W(P) ≤ G(P)`. For general simple polygons the ratio `G(P) / W(P)` can be of order
`n`, the number of vertices: take `n` lines in general position, a box containing all their
intersection points, and a thin spike at each point where a line crosses the box; then `W(P) = 1`
while about `n / 2` guards are needed. The question asks whether this also happens for orthogonal
polygons (all edges horizontal or vertical), and suggests that instead a constant factor bound
`G(P) ≤ C W(P)` might hold (perhaps with `C = 2`). `main` states that such a constant exists.

Formalization. The plane is `ℂ`. A polygon is given by its vertices `v : Fin n → ℂ`, `n ≥ 3`, with
consecutive vertices (cyclically, via `finRotate`) spanning the edges; it is simple when the
vertices are distinct and two distinct edges meet at most in a common endpoint, and orthogonal when
every edge is horizontal or vertical (consecutive collinear edges are allowed; they do not change
the region). The closed region `region v` is the boundary together with the points off the boundary
whose connected component in the complement of the boundary is bounded, i.e. the interior given by
the Jordan curve theorem. A point `p` sees `q` when the closed segment from `p` to `q` lies in the
closed region, following the definition that the connecting segment is nowhere exterior to `P`.
Guards and witnesses are points of the closed region. Since every guard set has at least `W(P)`
points and every witness set at most `G(P)` points, the existence of a guard set `S` and a witness
set `W` with `S.card ≤ C * W.card` is equivalent to `G(P) ≤ C W(P)`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_134753

def edge {n : ℕ} (v : Fin n → ℂ) (i : Fin n) : Set ℂ := segment ℝ (v i) (v (finRotate n i))

def boundary {n : ℕ} (v : Fin n → ℂ) : Set ℂ := ⋃ i, edge v i

def IsSimplePolygon {n : ℕ} (v : Fin n → ℂ) : Prop :=
  3 ≤ n ∧ Function.Injective v ∧
    ∀ i j : Fin n, i ≠ j →
      edge v i ∩ edge v j ⊆ ({v i, v (finRotate n i)} : Set ℂ) ∩ {v j, v (finRotate n j)}

def IsOrthogonal {n : ℕ} (v : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, (v (finRotate n i)).re = (v i).re ∨ (v (finRotate n i)).im = (v i).im

def region {n : ℕ} (v : Fin n → ℂ) : Set ℂ :=
  boundary v ∪
    {z | z ∉ boundary v ∧ Bornology.IsBounded (connectedComponentIn (boundary v)ᶜ z)}

def Sees {n : ℕ} (v : Fin n → ℂ) (p q : ℂ) : Prop := segment ℝ p q ⊆ region v

def IsGuardSet {n : ℕ} (v : Fin n → ℂ) (S : Finset ℂ) : Prop :=
  (S : Set ℂ) ⊆ region v ∧ ∀ x ∈ region v, ∃ g ∈ S, Sees v g x

def IsWitnessSet {n : ℕ} (v : Fin n → ℂ) (W : Finset ℂ) : Prop :=
  (W : Set ℂ) ⊆ region v ∧
    ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ∀ x : ℂ, ¬ (Sees v a x ∧ Sees v b x)

theorem main :
    ∃ C : ℕ, ∀ (n : ℕ) (v : Fin n → ℂ), IsSimplePolygon v → IsOrthogonal v →
      ∃ S W : Finset ℂ, IsGuardSet v S ∧ IsWitnessSet v W ∧ S.card ≤ C * W.card := by
  sorry

end OMA.S_mo_134753
