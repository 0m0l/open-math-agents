import Mathlib

/-!
# Can every carbon cage be blocked with n/3 plus a constant number of dimers?

Source: V. Andova, F. Kardoš and R. Škrekovski, Mathematical aspects of fullerenes (2014),
https://arxiv.org/abs/1405.2197
Problem: https://lefttosolve.com/p/fullerene-saturation-number-constant
Credit: @nlhoahiep

Question, as the source states it: "A fullerene graph is a finite 3-connected planar graph with all
vertices of degree 3 whose faces are all pentagons or hexagons. A matching of a graph is maximal if
no edge can be added to it. The saturation number s(F) is the smallest number of edges in a
maximal matching of F. Prove or disprove: there is a constant C such that s(F) ≤ n/3 + C for every
fullerene graph F, where n is its number of vertices."

Conventions:
* A fullerene graph on `Fin n` is a simple graph `G` that is cubic and 3-connected (`n ≥ 4` and
  `G` stays connected after deleting any two vertices), together with a plane embedding given by a
  rotation system: `rot v` sends each neighbour `u` of `v` to the next neighbour of `v` in the
  cyclic order around `v`, so it is a 3-cycle on the neighbours of `v`. The faces are the orbits of
  the face map `(u, v) ↦ (v, rot v u)` on darts (ordered adjacent pairs). The embedding is planar
  exactly when Euler's formula `V - E + F = 2` holds; every face has length `5` or `6`. A
  3-connected planar graph has a unique plane embedding up to reflection, so this is the source's
  notion. The number of faces is `∑_darts 1 / (length of the face of the dart)`.
* A matching is a finite set `M` of edges of `G`, no two sharing a vertex; it is maximal when every
  edge of `G` shares a vertex with an edge of `M`. `s(F) ≤ n/3 + C` says that some maximal matching
  has at most `n/3 + C` edges.

`main` states the positive answer. Its negation (fullerenes with `s(F) - n/3` unbounded)
disproves it.
-/

namespace OMA.S_fullerene_saturation_number_constant

open BigOperators

/-- The face map on darts: after the dart `(u, v)` comes `(v, rot v u)`. -/
def faceMap {n : ℕ} (rot : Fin n → Fin n → Fin n) (d : Fin n × Fin n) : Fin n × Fin n :=
  (d.2, rot d.2 d.1)

/-- `G` with the rotation system `rot` is a fullerene graph. -/
def IsFullerene {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n) : Prop :=
  -- cubic
  (∀ v, G.degree v = 3) ∧
  -- 3-connected
  4 ≤ n ∧ (∀ a b : Fin n, (G.induce ({a, b} : Set (Fin n))ᶜ).Connected) ∧
  -- `rot v` is a cyclic order on the neighbours of `v`
  (∀ v u, G.Adj v u → G.Adj v (rot v u) ∧ rot v u ≠ u ∧ rot v (rot v (rot v u)) = u) ∧
  -- faces are pentagons and hexagons
  (∀ u v, G.Adj u v →
    Function.minimalPeriod (faceMap rot) (u, v) = 5 ∨
      Function.minimalPeriod (faceMap rot) (u, v) = 6) ∧
  -- Euler's formula `V - E + F = 2`
  ((n : ℚ) - (3 * n / 2 : ℚ) +
      ∑ d ∈ (Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2),
        (1 / (Function.minimalPeriod (faceMap rot) d : ℚ)) = 2)

/-- `M` is a maximal matching of `G`. -/
def IsMaximalMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v, v ∈ e → v ∉ e') ∧
  ∀ e ∈ G.edgeSet, ∃ e' ∈ M, ∃ v, v ∈ e ∧ v ∈ e'

/-- Every fullerene graph has a maximal matching with at most `n/3 + C` edges. -/
theorem main :
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (rot : Fin n → Fin n → Fin n), IsFullerene G rot →
        ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧ (M.card : ℝ) ≤ n / 3 + C := by
  sorry

end OMA.S_fullerene_saturation_number_constant
