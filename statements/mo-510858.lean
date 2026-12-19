import Mathlib

/-!
# Graphs with polynomially many intersections of independent random walks

MathOverflow question 510858 by LeechLattice
https://mathoverflow.net/questions/510858

We take the graph to be connected, as needed for its shortest-path metric.
Vertex transitivity is expressed by graph automorphisms, and the common
degree is a positive finite integer. The walks start at the same vertex at
time zero and choose each neighbor with equal probability on every step.

Following the interpretation in the discussion, we take growth in
expectation. An intersection counts a pair of positive times at most `n`
when both walks are at the same vertex. Independence makes the meeting
probability a sum of products of the two marginal masses. The polynomial
lower bound is eventual in `n`, with a positive exponent and coefficient.
The lattice has its usual edge-path metric, the sum of coordinatewise
absolute differences. The conclusion uses the three dimensions listed in
the question and expresses quasi-isometry by distance distortion and
coarse surjectivity.
-/

namespace OMA.S_mo_510858

open Filter SimpleGraph
open scoped ENNReal

universe u

noncomputable def walkLaw {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (neighbors : ∀ x : V, (G.neighborFinset x).Nonempty) (start : V) : ℕ → PMF V
  | 0 => PMF.pure start
  | n + 1 => (walkLaw G neighbors start n).bind
      (fun x => PMF.uniformOfFinset (G.neighborFinset x) (neighbors x))

noncomputable def expectedIntersections {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (neighbors : ∀ x : V, (G.neighborFinset x).Nonempty) (start : V) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
    (∑' x : V, walkLaw G neighbors start i x * walkLaw G neighbors start j x).toReal

def latticeDistance {k : ℕ} (a b : Fin k → ℤ) : ℝ :=
  ∑ i, ((a i - b i).natAbs : ℝ)

def QuasiIsometricToLattice {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (f : V → Fin k → ℤ) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
    (∀ x y : V, (G.dist x y : ℝ) / A - B ≤ latticeDistance (f x) (f y) ∧
      latticeDistance (f x) (f y) ≤ A * (G.dist x y : ℝ) + B) ∧
    (∀ z : Fin k → ℤ, ∃ x : V, latticeDistance (f x) z ≤ B)

theorem main :
    ∀ (V : Type u) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
      (d : ℕ) (v : V) (neighbors : ∀ x : V, (G.neighborFinset x).Nonempty),
      G.Connected → 0 < d → G.IsRegularOfDegree d →
      (∀ x y : V, ∃ e : G ≃g G, e x = y) →
      (∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
        ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections G neighbors v n) →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ QuasiIsometricToLattice G k := by
  sorry

end OMA.S_mo_510858
