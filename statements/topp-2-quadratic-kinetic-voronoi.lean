import Mathlib

/-!
# A quadratic bound for changes in a planar kinetic Voronoi diagram at unit speed

Source: https://topp.openproblem.net/p2
Credit: @nlhoahiep

Question, as the problem states it (Problem 2 of The Open Problems Project, Demaine, Mitchell,
O'Rourke): "Is there a constant C such that, for every n and every generic collection of n points
moving linearly at unit speed in the plane, the Euclidean Voronoi diagram changes combinatorially
at most Cn² times? Sites p_i(t) = a_i + t v_i, i = 1,…,n, with a_i, v_i ∈ ℝ² and ‖v_i‖₂ = 1.
Generic motion: sites never coincide; collinearities of three sites and cocircularities of four
sites are isolated crossings occurring at distinct times; no four sites are collinear and no five
cocircular. Count the times at which the labeled Euclidean Voronoi diagram differs combinatorially
just before and just after."

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)`; time `t` ranges over `ℝ`.
* Collinearity of three sites is the vanishing of the orientation determinant `orient`;
  cocircularity of four sites is the vanishing of the in-circle determinant `incircle`. An
  "isolated crossing" is a zero at which the determinant changes sign (`Crosses`: every zero is
  isolated, with opposite signs on the two sides). "At distinct times": at any time at most one
  set of three or four sites is collinear, resp. cocircular (`Event`). This already excludes four
  collinear and five cocircular sites, which would give several such sets at one time.
* The labeled Voronoi diagram at time `t` is described by its faces: a nonempty set `s` of sites
  labels a face when some point is at the same distance `r` from all sites of `s` and at distance
  `> r` from every other site (cells for one site, edges for two, vertices for three), together
  with which of these faces are unbounded. `combType M t` records both, as predicates on sets of
  sites; two diagrams are combinatorially the same when these agree.
* A change time is a time `t` such that the combinatorial type is constant on `(t − ε, t)` and on
  `(t, t + ε)` for some `ε > 0`, with different values on the two sides. The number of change
  times is counted in `ℕ∞` (`Set.encard`), so infinitely many would violate any bound.

`main` states that such a constant exists (the answer "yes"). Its negation answers "no".
-/

namespace OMA.S_topp_2_quadratic_kinetic_voronoi

open Set

/-- The Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The orientation determinant: zero exactly when `a, b, c` are collinear. -/
def orient (a b c : Pt) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- The in-circle determinant: for `a, b, c` not collinear it is zero exactly when `d` lies on the
circle through `a, b, c`, and its sign tells on which side `d` lies. -/
def incircle (a b c d : Pt) : ℝ :=
  Matrix.det !![a 0 - d 0, a 1 - d 1, (a 0 - d 0) ^ 2 + (a 1 - d 1) ^ 2;
                b 0 - d 0, b 1 - d 1, (b 0 - d 0) ^ 2 + (b 1 - d 1) ^ 2;
                c 0 - d 0, c 1 - d 1, (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2]

/-- `n` sites moving linearly at unit speed: `p_i(t) = a_i + t v_i`, `‖v_i‖ = 1`. -/
structure Motion (n : ℕ) where
  a : Fin n → Pt
  v : Fin n → Pt
  unit_speed : ∀ i, ‖v i‖ = 1

/-- The position of site `i` at time `t`. -/
def Motion.pos {n : ℕ} (M : Motion n) (i : Fin n) (t : ℝ) : Pt :=
  M.a i + t • M.v i

/-- Every zero of `f` is an isolated crossing: `f` has opposite signs just before and just after. -/
def Crosses (f : ℝ → ℝ) : Prop :=
  ∀ t, f t = 0 → ∃ ε > 0, ∀ s ∈ Ioo (t - ε) t, ∀ u ∈ Ioo t (t + ε), f s * f u < 0

/-- At time `t`, the set `s` of sites is a collinear triple or a cocircular quadruple. -/
def Event {n : ℕ} (M : Motion n) (t : ℝ) (s : Finset (Fin n)) : Prop :=
  (s.card = 3 ∧ ∃ i j k, s = {i, j, k} ∧ orient (M.pos i t) (M.pos j t) (M.pos k t) = 0) ∨
  (s.card = 4 ∧ ∃ i j k l, s = {i, j, k, l} ∧
    incircle (M.pos i t) (M.pos j t) (M.pos k t) (M.pos l t) = 0)

/-- A generic motion, as in the problem. -/
def Generic {n : ℕ} (M : Motion n) : Prop :=
  (∀ t i j, i ≠ j → M.pos i t ≠ M.pos j t) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    Crosses fun t => orient (M.pos i t) (M.pos j t) (M.pos k t)) ∧
  (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    Crosses fun t => incircle (M.pos i t) (M.pos j t) (M.pos k t) (M.pos l t)) ∧
  (∀ t s s', Event M t s → Event M t s' → s = s')

/-- `x` is at a common distance `r` from the sites of `s` and farther than `r` from all others. -/
def Equidistant {n : ℕ} (M : Motion n) (t : ℝ) (s : Finset (Fin n)) (x : Pt) : Prop :=
  ∃ r : ℝ, (∀ i ∈ s, dist x (M.pos i t) = r) ∧ ∀ k ∉ s, r < dist x (M.pos k t)

/-- `s` labels a face of the Voronoi diagram at time `t`. -/
def Face {n : ℕ} (M : Motion n) (t : ℝ) (s : Finset (Fin n)) : Prop :=
  s.Nonempty ∧ ∃ x, Equidistant M t s x

/-- `s` labels an unbounded face of the Voronoi diagram at time `t`. -/
def FarFace {n : ℕ} (M : Motion n) (t : ℝ) (s : Finset (Fin n)) : Prop :=
  s.Nonempty ∧ ∀ R : ℝ, ∃ x, R < ‖x‖ ∧ Equidistant M t s x

/-- The combinatorial type of the labeled Voronoi diagram at time `t`. -/
def combType {n : ℕ} (M : Motion n) (t : ℝ) :
    (Finset (Fin n) → Prop) × (Finset (Fin n) → Prop) :=
  (Face M t, FarFace M t)

/-- The diagram differs combinatorially just before and just after time `t`. -/
def IsChange {n : ℕ} (M : Motion n) (t : ℝ) : Prop :=
  ∃ ε > 0, ∃ A B, A ≠ B ∧ (∀ s ∈ Ioo (t - ε) t, combType M s = A) ∧
    ∀ s ∈ Ioo t (t + ε), combType M s = B

/-- TOPP Problem 2: generic unit-speed linear motions cause `O(n²)` combinatorial changes of the
Voronoi diagram. -/
theorem main : ∃ C : ℕ, ∀ (n : ℕ) (M : Motion n), Generic M →
    {t : ℝ | IsChange M t}.encard ≤ ((C * n ^ 2 : ℕ) : ℕ∞) := by
  sorry

end OMA.S_topp_2_quadratic_kinetic_voronoi
