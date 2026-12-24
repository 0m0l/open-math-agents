import Mathlib

open scoped BoundedContinuousFunction
open MeasureTheory SchwartzMap Laplacian
namespace OMA.S_mo_106557

abbrev SpaceD (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

/-- Restrict real Schwartz tests to the domain, with the uniform norm. -/
noncomputable def restrictD {n : ℕ} (Ω : Set (SpaceD n)) :
    𝓢(SpaceD n, ℝ) →L[ℝ] (Ω →ᵇ ℝ) :=
  (BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Ω, SpaceD n))).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (SpaceD n) ℝ)

/-- Dirichlet by transposition. The source acts on continuous tests vanishing
at the boundary (a finite measure may be used). The boundary datum is given
by a smooth lift G. Green's second identity encodes its boundary pairing.
Requiring both tests and their Laplacians to vanish on the frontier makes
all pairings insensitive to boundary masses. The real tempered distribution
u is an extension of the solution on Ω. -/
theorem main : ∀ (n : ℕ) (Ω : Set (SpaceD n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (f : (Ω →ᵇ ℝ) →L[ℝ] ℝ)
      (G : 𝓢(SpaceD n, ℝ)),
    ∃ u : 𝓢(SpaceD n, ℝ) →L[ℝ] ℝ,
      (∃ U : (Ω →ᵇ ℝ) →L[ℝ] ℝ, u = U.comp (restrictD Ω)) ∧
      (∀ φ : 𝓢(SpaceD n, ℝ), tsupport φ ⊆ Ω → u (Δ φ) = f (restrictD Ω φ)) ∧
      (∀ φ : 𝓢(SpaceD n, ℝ), (∀ x ∈ frontier Ω, φ x = 0 ∧ Δ φ x = 0) →
        u (Δ φ) = f (restrictD Ω φ) + (∫ x in Ω, G x * Δ φ x) -
          (∫ x in Ω, Δ G x * φ x)) := by sorry

end OMA.S_mo_106557
