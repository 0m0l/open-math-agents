import Mathlib

/-!
# Obstructions for existence of a fiber wise covering space structure( A bundle of covering spaces)

Source: https://mathoverflow.net/questions/283228
Credit: @aysms

Let `S^n × T^n` be the trivial torus bundle over `S^n`, and suppose there is a continuous
fiber-preserving map `φ : TS^n → S^n × T^n` whose restriction to each fiber is a covering map.
The main question asks: does this imply `n = 1, 3, 7`? It is stated here in the affirmative.
(The follow-up questions in the post, about obstructions for general vector and torus bundles,
are not formalized.)

Conventions.
* `S^n` is the unit sphere of `ℝ^{n+1}` (`EuclideanSpace ℝ (Fin (n + 1))`), and its tangent
  bundle `TS^n` is the standard concrete model
  `{(x, v) ∈ ℝ^{n+1} × ℝ^{n+1} : ‖x‖ = 1, ⟪x, v⟫ = 0}` with the subspace topology; the fiber over
  `x` is the hyperplane `{v : ⟪x, v⟫ = 0}`.
* The torus is `T^n = (ℝ/ℤ)^n`, i.e. `Fin n → UnitAddCircle` with the product topology.
* Fiber preserving means that `φ (x, v)` lies over `x`; the restriction of `φ` to the fiber over
  `x` is the map `v ↦ (φ (x, v)).2` from that hyperplane to `T^n`, and it is required to be a
  covering map (`IsCoveringMap`).
* Dimension `n ≥ 1` is assumed (for `n = 0` the fibers are points and the map exists trivially,
  which is clearly outside the intended question).
-/

namespace OMA.S_mo_283228

/-- The ambient space `ℝ^{n+1}`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The tangent bundle `TS^n = {(x, v) : ‖x‖ = 1, ⟪x, v⟫ = 0}` of the unit sphere. -/
def TS (n : ℕ) : Set (E n × E n) :=
  {p | ‖p.1‖ = 1 ∧ inner ℝ p.1 p.2 = 0}

/-- The `n`-torus `(ℝ/ℤ)^n`. -/
abbrev Torus (n : ℕ) := Fin n → UnitAddCircle

/-- A continuous map `TS^n → S^n × T^n` that preserves fibers and restricts to a covering map
`{v : ⟪x, v⟫ = 0} → T^n` on the fiber over every `x ∈ S^n`. -/
def IsFiberwiseCovering {n : ℕ} (φ : TS n → Metric.sphere (0 : E n) 1 × Torus n) : Prop :=
  Continuous φ ∧ (∀ p : TS n, ((φ p).1 : E n) = p.1.1) ∧
    ∀ (x : E n) (hx : ‖x‖ = 1),
      IsCoveringMap (fun v : {v : E n // inner ℝ x v = 0} => (φ ⟨(x, v.1), hx, v.2⟩).2)

/-- If `TS^n` admits a fiber-preserving map to `S^n × T^n` that is a covering map on every
fiber, then `n ∈ {1, 3, 7}`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ φ : TS n → Metric.sphere (0 : E n) 1 × Torus n, IsFiberwiseCovering φ) →
    n = 1 ∨ n = 3 ∨ n = 7 := by
  sorry

end OMA.S_mo_283228
