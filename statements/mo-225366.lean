import Mathlib

/-!
# Two-conformal vector fields and the second variation of a metric

Source: https://mathoverflow.net/questions/225366/2-conformal-vector-fields-on-riemannian-manifolds

The question asks for the geometric meaning of the twice-iterated Lie derivative
`ℒ_ζ (ℒ_ζ g)` of a Riemannian metric. If `φ` is the local flow of the smooth vector
field `ζ`, this tensor is the second time derivative at zero of the pulled-back
metric `φ_t^*g`. The derivative is evaluated with the base point and the two
initial tangent vectors held fixed. Thus `ζ` is two-conformal precisely when
this acceleration of the metric is `ρ g` for a smooth real function `ρ` on the
manifold, as specified by the author in the comments.

The time domain is open around `(0, x)` for each `x`. It can depend on `x`, so
the vector field need not be complete. The local flow represents the vector
field through its infinitesimal generator.
-/

open Filter Function
open scoped ContDiff Manifold Topology

namespace OMA.S_mo_225366

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]

/-- A smooth local flow. Values outside the open domain are irrelevant. -/
structure LocalFlow (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] where
  domain : Set (ℝ × M)
  isOpen_domain : IsOpen domain
  toFun : ℝ → M → M
  mem_zero (x : M) : (0, x) ∈ domain
  map_zero (x : M) : toFun 0 x = x
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, Euc n) ∞
    (fun p : ℝ × M => toFun p.1 p.2) domain
  map_add {s t : ℝ} {x : M} :
    (t, x) ∈ domain → (s, toFun t x) ∈ domain → (s + t, x) ∈ domain →
      toFun (s + t) x = toFun s (toFun t x)

/-- Real-valued evaluation on two tangent vectors based at the same point. -/
abbrev TensorEval (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] :=
  (x : M) → TangentSpace 𝓘(ℝ, Euc n) x → TangentSpace 𝓘(ℝ, Euc n) x → ℝ

abbrev Metric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold 𝓘(ℝ, Euc n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Euc n) ∞ (Euc n)
    (TangentSpace 𝓘(ℝ, Euc n) : M → Type)

noncomputable def metricEval [IsManifold 𝓘(ℝ, Euc n) ∞ M] (g : Metric n M) : TensorEval n M := fun x u v => g.inner x u v

/-- Pullback by the flow, evaluated at a fixed point and pair of tangent vectors. -/
noncomputable def pullbackAt (φ : LocalFlow n M) (a : TensorEval n M)
    (x : M) (u v : TangentSpace 𝓘(ℝ, Euc n) x) (t : ℝ) : ℝ :=
  let dφ := mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x
  a (φ.toFun t x) (dφ u) (dφ v)

/-- The Lie derivative defined as the infinitesimal change under pullback by the flow. -/
noncomputable def lieDerivative (φ : LocalFlow n M) (a : TensorEval n M) :
    TensorEval n M :=
  fun x u v => deriv (pullbackAt φ a x u v) 0

theorem main :
    ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold 𝓘(ℝ, Euc n) ∞ M] (φ : LocalFlow n M) (g : Metric n M),
    (∀ x u v, lieDerivative φ (lieDerivative φ (metricEval g)) x u v =
      deriv (deriv (pullbackAt φ (metricEval g) x u v)) 0) ∧
    ((∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, ℝ) ∞ ρ ∧
        ∀ x u v, lieDerivative φ (lieDerivative φ (metricEval g)) x u v =
          ρ x * metricEval g x u v) ↔
      ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, ℝ) ∞ ρ ∧
        ∀ x u v, deriv (deriv (pullbackAt φ (metricEval g) x u v)) 0 =
          ρ x * metricEval g x u v) := by
  sorry

end OMA.S_mo_225366
