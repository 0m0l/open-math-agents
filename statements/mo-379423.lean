import Mathlib

/-!
# Illuminating a just-barely irrational polygon

Source: MathOverflow question 379423, https://mathoverflow.net/questions/379423

A polygon is rational if all of its angles are rational multiples of `π`. Lelièvre, Monteil and
Weiss (Everything is illuminated, Geom. Topol. 20 (2016)) proved that in a rational polygon every
point `x` illuminates all but finitely many points `y`, that is, for all but finitely many `y`
there is a billiard trajectory (angle of incidence equals angle of reflection at the edges) from
`x` to `y`. The question asks: if all vertex angles of the polygon `P` are rational multiples of
`π` except for exactly two irrational ones, is it true that every point `x` illuminates the whole
of `P`, i.e. no point is dark? `main` states that the answer is yes.

Formalization. A polygon is given by its vertices `v : Fin n → ℂ`, `n ≥ 3`, listed so that
consecutive vertices (cyclically, via `finRotate`) span the edges. It is simple when the vertices
are distinct and two distinct edges meet at most in a common endpoint. Every simple polygon can be
listed counterclockwise, so we assume positive signed area (`signedArea2` is twice the signed area,
by the shoelace formula); then the interior lies to the left of each edge and the interior angle
at `v i` is the counterclockwise angle from the direction of the next vertex to the direction of
the previous one, normalized to `(0, 2π]`. The interior `inside v` is the set of points off the
boundary whose connected component in the complement of the boundary is bounded. A light path from
`x` to `y` is a finite polygonal path `x = q 0, q 1, …, q (m + 1) = y` whose open segments lie in
the interior and whose intermediate points lie in the relative interior of an edge (so the path
never meets a vertex), with the reflection law there: the outgoing direction is the mirror image
of the incoming direction in the line of the edge, and the reflection in the line through `0` and
`b - a` is the map `z ↦ (b - a) ^ 2 * conj z / ‖b - a‖ ^ 2`, so up to a positive factor the
outgoing vector is `(b - a) ^ 2 * conj (incoming vector)`. We consider light sources and targets
in the interior of the polygon.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_379423

open Complex

def edge {n : ℕ} (v : Fin n → ℂ) (i : Fin n) : Set ℂ := segment ℝ (v i) (v (finRotate n i))

def boundary {n : ℕ} (v : Fin n → ℂ) : Set ℂ := ⋃ i, edge v i

def IsSimplePolygon {n : ℕ} (v : Fin n → ℂ) : Prop :=
  3 ≤ n ∧ Function.Injective v ∧
    ∀ i j : Fin n, i ≠ j →
      edge v i ∩ edge v j ⊆ ({v i, v (finRotate n i)} : Set ℂ) ∩ {v j, v (finRotate n j)}

def signedArea2 {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i, ((starRingEnd ℂ) (v i) * v (finRotate n i)).im

def inside {n : ℕ} (v : Fin n → ℂ) : Set ℂ :=
  {z | z ∉ boundary v ∧ Bornology.IsBounded (connectedComponentIn (boundary v)ᶜ z)}

noncomputable def angle {n : ℕ} (v : Fin n → ℂ) (i : Fin n) : ℝ :=
  toIocMod Real.two_pi_pos 0
    (Complex.arg ((v ((finRotate n).symm i) - v i) / (v (finRotate n i) - v i)))

def RationalAngle (θ : ℝ) : Prop := ∃ q : ℚ, θ = q * Real.pi

def Illuminates {n : ℕ} (v : Fin n → ℂ) (x y : ℂ) : Prop :=
  ∃ m : ℕ, ∃ q : Fin (m + 2) → ℂ, q 0 = x ∧ q (Fin.last (m + 1)) = y ∧
    (∀ j : Fin (m + 1), openSegment ℝ (q j.castSucc) (q j.succ) ⊆ inside v) ∧
    ∀ j : Fin m, ∃ i : Fin n,
      q j.succ.castSucc ∈ openSegment ℝ (v i) (v (finRotate n i)) ∧
      ∃ c : ℝ, 0 < c ∧
        q j.succ.succ - q j.succ.castSucc =
          (c : ℂ) * (v (finRotate n i) - v i) ^ 2 *
            (starRingEnd ℂ) (q j.succ.castSucc - q j.castSucc.castSucc)

theorem main :
    ∀ (n : ℕ) (v : Fin n → ℂ), IsSimplePolygon v → 0 < signedArea2 v →
      {i : Fin n | ¬ RationalAngle (angle v i)}.ncard = 2 →
        ∀ x ∈ inside v, ∀ y ∈ inside v, Illuminates v x y := by
  sorry

end OMA.S_mo_379423
