import Mathlib

/-!
Source: https://mathoverflow.net/questions/215054

Let M be a compact Riemannian manifold without conjugate points and let its universal cover
carry the lifted metric. Fix p in the cover. For each x outside the closed ball of radius 1
around p, let N(x) be the inward unit normal to the geodesic sphere through x centered at p.
Does a finite constant k bound the Sasaki distance from N(x) to N(y) by k times the base
distance from x to y, for every pair x, y outside that ball?

The cover is written in global vector space coordinates. This is possible because, on the
universal cover of a complete manifold without conjugate points, the exponential at any
point is a diffeomorphism. Conversely, a smooth metric in these coordinates with a global
exponential diffeomorphism at every point and a compact quotient by the covering
transformations gives the geometry in the question. The metric and its connection are
expressed by bilinear forms in these coordinates. Metric compatibility and symmetry in
the lower arguments identify the connection with the Levi-Civita connection.

The base distance is the length of the unique minimizing geodesic, equivalently the norm
of the inverse exponential vector. The ball cutoff is strict and the Lipschitz constant
may depend on the cover and the center. There is no dimension restriction in the source.
The Sasaki distance is intrinsic to the complement of the zero section, as in the question.
It is the infimum of the lengths of continuously differentiable paths in that complement, with value infinity
if there is no path. In particular this definition does not allow a path to cross the
zero section in dimension one.
-/

namespace OMA.S_mo_215054

open Set
open scoped ContDiff ENNReal NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lifted Riemannian geometry with complete, globally invertible exponential maps. -/
structure Geometry (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  metric : E → E →L[ℝ] E →L[ℝ] ℝ
  metric_smooth : ContDiff ℝ (∞ : ℕ∞ω) metric
  metric_symm : ∀ x u v, metric x u v = metric x v u
  metric_pos : ∀ x u, u ≠ 0 → 0 < metric x u u
  connection : E → E →L[ℝ] E →L[ℝ] E
  connection_smooth : ContDiff ℝ (∞ : ℕ∞ω) connection
  torsion_free : ∀ x u v, connection x u v = connection x v u
  compatible : ∀ x w u v,
    fderiv ℝ metric x w u v =
      metric x (connection x w u) v + metric x u (connection x w v)
  exponential : E → E ≃ E
  exponential_smooth : ∀ x, ContDiff ℝ (∞ : ℕ∞ω) (exponential x)
  inverse_smooth : ∀ x, ContDiff ℝ (∞ : ℕ∞ω) (exponential x).symm
  exponential_zero : ∀ x, exponential x 0 = x
  initial_velocity : ∀ x v, deriv (fun t : ℝ => exponential x (t • v)) 0 = v
  geodesic_equation : ∀ x v t,
    let γ := fun s : ℝ => exponential x (s • v)
    deriv (deriv γ) t + connection (γ t) (deriv γ t) (deriv γ t) = 0

/-- The cover has a compact base and its lifted metric descends to that base.
Deck isometries act transitively on each fiber of a universal covering. -/
def IsLiftedMetric (g : Geometry E) {M : Type} [TopologicalSpace M] (π : E → M) : Prop :=
  Function.Surjective π ∧ IsCoveringMap π ∧
    ∀ x y, π x = π y →
      ∃ F : E ≃ E, F x = y ∧ ContDiff ℝ (∞ : ℕ∞ω) F ∧ ContDiff ℝ (∞ : ℕ∞ω) F.symm ∧
        (∀ z, π (F z) = π z) ∧
        ∀ z u v, g.metric (F z) (fderiv ℝ F z u) (fderiv ℝ F z v) = g.metric z u v

namespace Geometry

noncomputable def baseDist (g : Geometry E) (x y : E) : ℝ :=
  let v := (g.exponential x).symm y
  Real.sqrt (g.metric x v v)

noncomputable def inwardNormal (g : Geometry E) (p x : E) : E × E :=
  (x, -(g.baseDist p x)⁻¹ •
    deriv (fun t : ℝ => g.exponential p (t • (g.exponential p).symm x)) 1)

noncomputable def sasakiSpeed (g : Geometry E) (z w : E × E) : ℝ :=
  let vertical := w.2 + g.connection z.1 w.1 z.2
  Real.sqrt (g.metric z.1 w.1 w.1 + g.metric z.1 vertical vertical)

noncomputable def sasakiDist (g : Geometry E) (a b : E × E) : ℝ≥0∞ :=
  ⨅ γ : { γ : ℝ → E × E // γ 0 = a ∧ γ 1 = b ∧
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ ∀ t ∈ Icc 0 1, (γ t).2 ≠ 0 },
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
      (g.sasakiSpeed (γ.val t) (derivWithin γ.val (Icc 0 1) t))

end Geometry

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      (g : Geometry E) (π : E → M), IsLiftedMetric g π →
    ∀ p : E, ∃ k : ℝ≥0, ∀ x y : E, 1 < g.baseDist p x → 1 < g.baseDist p y →
      g.sasakiDist (g.inwardNormal p x) (g.inwardNormal p y) ≤
        (k : ℝ≥0∞) * ENNReal.ofReal (g.baseDist x y) := by
  sorry

end OMA.S_mo_215054
