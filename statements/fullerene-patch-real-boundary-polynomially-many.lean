import Mathlib

/-!
# Can the hole in a carbon cage be filled in only polynomially many ways?

Source: https://arxiv.org/abs/0907.2627 (G. Brinkmann, J. Goedgebeur, B. D. McKay, generation of
fullerene patches)
Problem: https://lefttosolve.com/p/fullerene-patch-real-boundary-polynomially-many
Credit: @nlhoahiep

Question, as the source states it: "A fullerene patch is a finite 2-connected plane graph in which
every bounded face has length 5 or 6, every vertex on the outer cycle has degree 2 or 3, and every
other vertex has degree 3. A patch G is a solution of a cyclic sequence S=(x_0,…,x_{n−1}) of twos
and threes if its outer cycle can be labelled v_0,…,v_{n−1} in order with deg(v_i)=x_i for all i.
Two solutions of S with labelled outer cycles are the same if there is an isomorphism of graphs
between them that sends v_i to v_i for every i. The complement of S is the sequence
(5−x_0,…,5−x_{n−1}). Call S real if both S and its complement have a solution, and let
f_5(S)=6−d_2+d_3, where d_2 and d_3 are the numbers of twos and threes in S. Is there a polynomial p
such that every real sequence S of length n with f_5(S)≤5 has at most p(n) different solutions?"

Conventions:
* A plane graph is a simple graph on `Fin m` with a rotation system: `rot v` cyclically permutes
  the neighbours of `v` (each neighbour reaches every other one by iterating `rot v`). Faces are the
  orbits of the face map `(u, v) ↦ (v, rot v u)` on darts (ordered adjacent pairs); the embedding
  is planar exactly when the graph is connected and `V − E + F = 2`, where `E` is half the number
  of darts and `F = ∑_darts 1 / (length of the face of the dart)`.
* A patch carries a dart `d₀` whose face is the outer face; its boundary vertices
  `v_i = (first vertex of the i-th dart of the face)`, `i < n`, are distinct, so the outer face is
  the cycle `v_0, …, v_{n−1}` (in this order; the mirror embedding gives the reverse order). Every
  other face has length `5` or `6`. Degrees are `ncard` of neighbour sets.
* 2-connected: at least three vertices, and the graph stays connected after deleting any vertex.
* The sequence `S` is a function `Fin n → ℕ` with values `2` or `3`, read cyclically; the patch is a
  solution when `deg v_i = S i` and every vertex off the boundary has degree `3`.
* "At most `p(n)` different solutions": every family of solutions that are pairwise not the same
  (no graph isomorphism fixing every `v_i`) has at most `p(n)` members. The polynomial has natural
  coefficients, which is no restriction for an upper bound.

`main` states the positive answer. Its negation (no polynomial bound) answers the question
negatively.
-/

namespace OMA.S_fullerene_patch_real_boundary_polynomially_many

open BigOperators

/-- A plane graph on `Fin m` with a rotation system and a dart on its outer face. -/
structure Patch where
  m : ℕ
  G : SimpleGraph (Fin m)
  rot : Fin m → Fin m → Fin m
  d₀ : Fin m × Fin m

/-- The face map on darts. -/
def Patch.faceMap (P : Patch) (d : Fin P.m × Fin P.m) : Fin P.m × Fin P.m :=
  (d.2, P.rot d.2 d.1)

/-- The `i`-th boundary vertex of the outer face. -/
def Patch.bdry (P : Patch) (i : ℕ) : Fin P.m :=
  (P.faceMap^[i] P.d₀).1

/-- The degree of a vertex. -/
noncomputable def Patch.deg (P : Patch) (v : Fin P.m) : ℕ :=
  (P.G.neighborSet v).ncard

open Classical in
/-- `P` is a fullerene patch solving the cyclic sequence `S` of length `n`. -/
def IsSolution {n : ℕ} (S : Fin n → ℕ) (P : Patch) : Prop :=
  -- 2-connected
  3 ≤ P.m ∧ P.G.Connected ∧ (∀ a : Fin P.m, (P.G.induce ({a} : Set (Fin P.m))ᶜ).Connected) ∧
  -- rotation system
  (∀ v u, P.G.Adj v u →
    P.G.Adj v (P.rot v u) ∧ ∀ w, P.G.Adj v w → ∃ k : ℕ, (P.rot v)^[k] u = w) ∧
  -- planarity: Euler's formula
  ((P.m : ℚ) - ((Finset.univ.filter fun d : Fin P.m × Fin P.m => P.G.Adj d.1 d.2).card : ℚ) / 2 +
      ∑ d ∈ (Finset.univ.filter fun d : Fin P.m × Fin P.m => P.G.Adj d.1 d.2),
        (1 / (Function.minimalPeriod P.faceMap d : ℚ)) = 2) ∧
  -- the outer face is the cycle `v_0, …, v_{n-1}`
  P.G.Adj P.d₀.1 P.d₀.2 ∧ Function.minimalPeriod P.faceMap P.d₀ = n ∧
  Function.Injective (fun i : Fin n => P.bdry i) ∧
  -- the other faces are pentagons and hexagons
  (∀ d : Fin P.m × Fin P.m, P.G.Adj d.1 d.2 → (¬ ∃ k : ℕ, P.faceMap^[k] P.d₀ = d) →
    Function.minimalPeriod P.faceMap d = 5 ∨ Function.minimalPeriod P.faceMap d = 6) ∧
  -- degrees
  (∀ i : Fin n, P.deg (P.bdry i) = S i) ∧
  ∀ w : Fin P.m, (∀ i : Fin n, P.bdry i ≠ w) → P.deg w = 3

/-- Two solutions of a sequence of length `n` are the same: a graph isomorphism fixing every
`v_i`. -/
def Same (n : ℕ) (P Q : Patch) : Prop :=
  ∃ e : Fin P.m ≃ Fin Q.m, (∀ a b, P.G.Adj a b ↔ Q.G.Adj (e a) (e b)) ∧
    ∀ i : Fin n, e (P.bdry i) = Q.bdry i

/-- `S` is real: `S` and its complement both have solutions. -/
def IsReal {n : ℕ} (S : Fin n → ℕ) : Prop :=
  (∃ P, IsSolution S P) ∧ ∃ P, IsSolution (fun i => 5 - S i) P

/-- Real boundary sequences with at most five pentagons have polynomially many fillings. -/
theorem main :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (S : Fin n → ℕ), (∀ i, S i = 2 ∨ S i = 3) → IsReal S →
      (6 : ℤ) - (Finset.univ.filter fun i => S i = 2).card +
          (Finset.univ.filter fun i => S i = 3).card ≤ 5 →
        ∀ (k : ℕ) (P : Fin k → Patch), (∀ j, IsSolution S (P j)) →
          (∀ j j', j ≠ j' → ¬ Same n (P j) (P j')) → k ≤ p.eval n := by
  sorry

end OMA.S_fullerene_patch_real_boundary_polynomially_many
