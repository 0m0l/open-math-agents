import Mathlib

/-! Source: Columbu, Díaz Fuentes and Frassu, arXiv:2311.06526, model (N).
A parameter interplay giving a uniform density bound is asked for. We use
equal sensitivity exponents and monotone net repellent production. The two
signals are eliminated using their mean-zero Neumann Poisson equations.
On a smooth bounded habitat with normalized volume, pair the density
equation with A(u) and the combined Poisson equation with P(u). The
no-flux identities below allow arbitrary smooth scalar tests. gradNorm is
the length of the density gradient, and mixed is its inner product with
the gradient of the combined signal xi*w-chi*v.
Credit: @dr-jun. -/
namespace OMA.S_arxiv_2311_06526
open MeasureTheory Set
noncomputable section

def diffusion (m s : ℝ) : ℝ := (1 + max s 0) ^ (m-1)

variable {X : Type} [MeasurableSpace X]

/-- The no-flux density and Poisson equations tested against scalar functions
of the density. All integrals use the same normalized spatial measure. -/
def NoFluxModel (ν : Measure X) (u gradNorm mixed : ℝ → X → ℝ) (H : ℝ → ℝ)
    (m₁ m lam mu r T : ℝ) : Prop :=
  (∀ F A B : ℝ → ℝ, (∀ s, HasDerivAt F (A s) s) → (∀ s, HasDerivAt A (B s) s) → Continuous B →
    ContinuousOn (fun t => ∫ x, F (u t x) ∂ν) (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T,
    let s := u t
    HasDerivAt (fun t' => ∫ x, F (u t' x) ∂ν)
      (0 - (∫ x, B (s x) * diffusion m₁ (s x) * (gradNorm t x)^2 ∂ν)
        - (∫ x, B (s x) * s x * diffusion m (s x) * mixed t x ∂ν)
        + (∫ x, A (s x) * (s x * (lam - mu * (s x)^(r-1))) ∂ν)) t) ∧
  (∀ P B : ℝ → ℝ, (∀ s, HasDerivAt P (B s) s) → Continuous B → ∀ t ∈ Ioo 0 T,
    let s := u t
    (∫ x, B (s x) * mixed t x ∂ν) =
      ∫ x, P (s x) * (H (s x) - ∫ y, H (s y) ∂ν) ∂ν)

/-- On every finite existence interval, a carrying-capacity barrier that
dominates the initial density bounds the density at every location and time. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    (u gradNorm mixed : ℝ → X → ℝ) (f g : ℝ → ℝ) (m₁ m lam mu r chi xi T K : ℝ),
    0 ≤ T → 0 ≤ K → 0 < lam → 0 < mu → 1 < r → 0 < chi → 0 < xi →
    Continuous f → Continuous g →
    MonotoneOn (fun s => xi*g s - chi*f s) (Ici 0) →
    (∀ t ∈ Icc 0 T, Continuous (u t) ∧ ∀ x, 0 ≤ u t x) →
    NoFluxModel ν u gradNorm mixed (fun s => xi*g s - chi*f s) m₁ m lam mu r T →
    (∀ x, u 0 x ≤ K) → ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ max K ((lam/mu)^((r-1)⁻¹)) := by sorry

end
end OMA.S_arxiv_2311_06526
