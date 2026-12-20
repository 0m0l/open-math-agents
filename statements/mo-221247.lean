import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

/-!
Over ℂ the Zariski tangent space at 0 of C−C is all ℂ^g.
Thus 0 is singular for g>2 since the dimension of the image of
C × C is at most two. This addresses the singularity at the origin,
without a classification of the other points.

Use the local integral definition of the Abel–Jacobi map. In a parameter
centered at p, write a basis of holomorphic differentials as ω_i dz.
W p t denotes its vector of coefficients along the real coordinate
segment (extend continuously outside a smaller segment). Integrating
from 0 to t produces a lift of [q(t)−p]. The independence hypothesis
says precisely that a fixed linear combination of basis forms vanishing
at every p has zero coefficients. D is the germ of C−C lifted about 0.
We prove that every local defining equation has zero differential,
by deriving the derivatives of the Abel integrals, not assuming them.
-/
namespace OMA.S_mo_221247

open Filter
open scoped Topology

noncomputable def arc {g : ℕ} {P : Type} (W : P → ℝ → Fin g → ℂ) (p : P) (t : ℝ) :=
  ∫ x in (0:ℝ)..t, W p x

theorem main :
    ∀ (g : ℕ), 2 < g → ∀ (P : Type) (W : P → ℝ → Fin g → ℂ)
      (D : Set (Fin g → ℂ)),
    (∀ p, Continuous (W p)) →
    (∀ c : Fin g → ℂ, (∀ p, ∑ i, W p 0 i * c i = 0) → c = 0) →
    (∀ p, ∀ᶠ t in 𝓝 (0:ℝ), arc W p t ∈ D) →
    ∀ (F : (Fin g → ℂ) → ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ),
    HasFDerivAt F L 0 → (∀ᶠ z in 𝓝 (0 : Fin g → ℂ), z ∈ D → F z = 0) →
    L = 0 := by
  sorry

end OMA.S_mo_221247
