import Mathlib

/-!
# Uniform strictly plurisubharmonic exhaustions on Stein manifolds

Source: https://mathoverflow.net/questions/458398

Every Stein manifold admits a closed holomorphic embedding into a finite-dimensional
complex Euclidean space by the Remmert–Bishop–Narasimhan embedding theorem.
See Forstnerič, *Oka manifolds: From Oka to Stein and back*, Section 3.
In this presentation each complex tangent vector is the velocity of a holomorphic
disk germ, obtained from a complex line in a local chart. Locally the tangent bundle
is the kernel of the derivative of a holomorphic submersion defining the submanifold,
so it is closed in the product of the submanifold and its ambient vector space.
The squared tangent norm of any Kähler metric is continuous on this bundle and
homogeneous of degree two under real scaling.

The theorem constructs a smooth exhaustion in this embedded presentation and tests
its Levi bound on every holomorphic disk germ. The quarter Laplacian along a disk
is the Levi quadratic form on its initial velocity. The normalization of this
quadratic form only changes the positive constant in the original question.
Consequently a Stein manifold admits the required exhaustion with respect to
every Kähler metric, including a metric pulled back to a Stein universal cover.
-/

namespace OMA.S_mo_458398

open scoped ContDiff Topology

/-- The complex tangent vectors represented by velocities of holomorphic disk germs. -/
def diskTangents {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) : Set (S × E) :=
  {p | ∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = p.1.val ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ S) ∧ deriv γ 0 = p.2}

/-- The Levi quadratic form evaluated along a holomorphic disk at its center. -/
noncomputable def diskLevi {E : Type*} (φ : E → ℝ) (γ : ℂ → E) : ℝ :=
  (deriv (deriv (fun t : ℝ => φ (γ (t : ℂ)))) 0 +
    deriv (deriv (fun t : ℝ => φ (γ ((t : ℂ) * Complex.I)))) 0) / 4

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [ProperSpace E]
      (S : Set E) (q : diskTangents S → ℝ), IsClosed S → IsClosed (diskTangents S) →
      Continuous q →
      (∀ (v w : diskTangents S) (r : ℝ), w.val = (v.val.1, r • v.val.2) →
        q w = r ^ 2 * q v) →
      ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧
        (∀ a : ℝ, IsCompact {x : S | φ x.val ≤ a}) ∧
        (∀ (γ : ℂ → E) (hγ : AnalyticAt ℂ γ 0) (x : S) (hx : γ 0 = x.val)
          (hS : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ S),
            q ⟨(x, deriv γ 0), γ, hγ, hx, hS, rfl⟩ ≤ diskLevi φ γ) := by
  sorry

end OMA.S_mo_458398
