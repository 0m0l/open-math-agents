import Mathlib

/-!
# Does a Hadamard expander exist?

Source: https://arxiv.org/abs/1808.02179
Credit: @SkylerIreland

A Hadamard space is a complete geodesic metric space `(X, d)` of global nonpositive curvature in
the sense of Alexandrov (equivalently, a complete CAT(0) space): for all `x, y ∈ X` and every
`t ∈ [0, 1]` there is a point `w ∈ X` such that for every `z ∈ X`,
`d(z, w)² ≤ (1 - t) d(z, x)² + t d(z, y)² - t (1 - t) d(x, y)²`.
Graphs are finite, connected and regular. A sequence of graphs `G(n)` is an expander with respect
to a metric space `X` if `|V(G(n))| → ∞`, the degree of `G(n)` is bounded independently of `n`,
and there is `γ ∈ (0, ∞)` such that for every `n` and every labeling `{x_u}` of the vertices in
`X`, `(1/|V|²) ∑_{(u,v) ∈ V × V} d(x_u, x_v)² ≤ (γ/|E|) ∑_{{u,v} ∈ E} d(x_u, x_v)²` (the left
average over ordered pairs, the right one over undirected edges). A Hadamard expander is a
sequence of graphs that is an expander with respect to every Hadamard space, `γ` depending on the
space. Question: does a Hadamard expander exist?

`G(n)` is a simple graph on `Fin (N n)`; its degree is the common size of the neighbourhoods. A
complete metric space with the inequality for every `t` is geodesic (the cases `z = x` and `z = y`
put `w` on a geodesic from `x` to `y`), so it is a Hadamard space. Spaces are taken in `Type`: the
closed convex hull of countably many points of a Hadamard space is again one and has at most
continuum many points, so this changes nothing.
-/

namespace OMA.S_hadamard_expander

/-- `X` is a Hadamard space. -/
def IsHadamard (X : Type) [MetricSpace X] : Prop :=
  CompleteSpace X ∧ ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ w : X, ∀ z : X,
    dist z w ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

open Classical in
/-- `∑_{{u,v} ∈ E} d(x_u, x_v)²`, as half the sum over ordered adjacent pairs. -/
noncomputable def edgeSum {X : Type} [MetricSpace X] {N : ℕ} (G : SimpleGraph (Fin N))
    (x : Fin N → X) : ℝ :=
  (∑ u, ∑ v, if G.Adj u v then dist (x u) (x v) ^ 2 else 0) / 2

theorem main : ∃ (N : ℕ → ℕ) (G : ∀ n, SimpleGraph (Fin (N n))),
    Filter.Tendsto N Filter.atTop Filter.atTop ∧ (∀ n, (G n).Connected) ∧
    (∃ D : ℕ, ∀ n, ∃ d ≤ D, ∀ v, ((G n).neighborSet v).ncard = d) ∧
    ∀ (X : Type) [MetricSpace X], IsHadamard X → ∃ γ : ℝ, 0 < γ ∧ ∀ n, ∀ x : Fin (N n) → X,
      (∑ u, ∑ v, dist (x u) (x v) ^ 2) / (N n : ℝ) ^ 2 ≤
        γ / ((G n).edgeSet.ncard : ℝ) * edgeSum (G n) x := by
  sorry

end OMA.S_hadamard_expander
