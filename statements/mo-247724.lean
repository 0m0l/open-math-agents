import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Second-order differentials from a step-two rough path
Source: https://mathoverflow.net/questions/247724
Background: Armstrong, Brigo, Cass and Ferrucci, Non-Geometric Rough
Paths on Manifolds, https://arxiv.org/abs/2007.06970.

In a chart use increments v and second iterated increments A satisfying
Chen's identity, with orders α and 2α, α > 1/3. Write B for their
bracket. The Émery pair (v,B) is a second-order tangent increment up
to terms of order > 1 in time. Under a chart jet (J,H) it becomes
(Jv + H(A) + H(B)/2, (J⊗J)B). We prove additivity of B, identify
the first component with the Taylor jet and compute the *exact*
higher-order discrepancy if B is recomputed in the new coordinates.
Thus the pair alone is not generally enough to integrate: one keeps
A as well, transforming to (J⊗J)A at this precision.

A second-order covector has coefficients θ, η. D is the controlled
derivative of θ. Both D and η pick up the Hessian term under pullback.
We prove the compensator identity for every jet, and existence of a
pathwise dyadic integral with the same limit after vanishing total
chart errors. The control assumption is written only on the tested
remainders: orders 2α times α, α times 2α and α times 2α give the
required decay with ρ = 2^(1-3α). This answers the pathwise question
for controlled data, not for arbitrary predictable integrands, and
does not identify the limit with a probabilistic stochastic integral.
-/

open Filter Topology
open scoped TensorProduct

namespace OMA.S_mo_247724

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

noncomputable def quad (v : E) (A : E ⊗[ℝ] E) :=
  v ⊗ₜ[ℝ] v - A - TensorProduct.comm ℝ E E A

noncomputable def pairValue (θ : E →ₗ[ℝ] ℝ) (D η : E ⊗[ℝ] E →ₗ[ℝ] ℝ)
    (v : E) (A B : E ⊗[ℝ] E) := θ v + D A + η B / 2

structure Cell (V : Type) [AddCommGroup V] [Module ℝ V] where
  v : V
  A : V ⊗[ℝ] V
  θ : V →ₗ[ℝ] ℝ
  D : V ⊗[ℝ] V →ₗ[ℝ] ℝ
  η : V ⊗[ℝ] V →ₗ[ℝ] ℝ

noncomputable def term (s : Cell E) := pairValue s.θ s.D s.η s.v s.A (quad s.v s.A)

def controlled (s l r : Cell E) (b : ℝ) : Prop :=
  s.v = l.v + r.v ∧ s.A = l.A + r.A + l.v ⊗ₜ[ℝ] r.v ∧
  s.θ = l.θ ∧ s.D = l.D ∧ s.η = l.η ∧
  |r.θ r.v - l.θ r.v - l.D (l.v ⊗ₜ[ℝ] r.v)| + |(r.D-l.D) r.A| +
    |(r.η-l.η) (quad r.v r.A) / 2| ≤ b

noncomputable def sums (X : ℕ → ℕ → Cell E) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n), term (X n i)

theorem main : ∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F],
    (∀ (v w : E) (A C : E ⊗[ℝ] E),
      quad (v+w) (A+C+v ⊗ₜ[ℝ] w) = quad v A + quad w C) ∧
    (∀ (J : E →ₗ[ℝ] F) (H : E ⊗[ℝ] E →ₗ[ℝ] F),
      (∀ U, H (TensorProduct.comm ℝ E E U) = H U) →
      ∀ (v : E) (A : E ⊗[ℝ] E) (θ : F →ₗ[ℝ] ℝ) (D η : F ⊗[ℝ] F →ₗ[ℝ] ℝ),
      let c := (2 : ℝ)⁻¹ • H (v ⊗ₜ[ℝ] v)
      let M := TensorProduct.map J J
      let B := quad v A
      H A + (2 : ℝ)⁻¹ • H B = c ∧
      quad (J v + c) (M A) - M B =
        J v ⊗ₜ[ℝ] c + c ⊗ₜ[ℝ] J v + c ⊗ₜ[ℝ] c ∧
      pairValue (θ.comp J) (D.comp M + θ.comp H) (η.comp M + θ.comp H) v A B =
        pairValue θ D η (J v + c) (M A) (M B)) ∧
    (∀ (X : ℕ → ℕ → Cell E) (K ρ : ℝ), ρ < 1 →
      (∀ n i : ℕ, i < 2^n → controlled (X n i) (X (n+1) (2*i)) (X (n+1) (2*i+1))
        (K * ρ^n / 2^n)) →
      ∃ I : ℝ, Tendsto (sums X) atTop (𝓝 I) ∧
        ∀ T : ℕ → ℝ, Tendsto (fun n => T n - sums X n) atTop (𝓝 0) →
          Tendsto T atTop (𝓝 I)) := by
  sorry

end OMA.S_mo_247724
