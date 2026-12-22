import Mathlib

/-!
# Schwartz-space invariance under the unitary group of a pseudodifferential operator

Source: https://mathoverflow.net/questions/295752
Credit: @shingokmg

This is the second question in the post. Use Kohn–Nirenberg quantization with
Mathlib's Fourier normalization and read the symbol estimates pointwise.
The norms of the mixed Fréchet derivatives express the bounds for every pair
of coordinate multiindices of the same orders. The group is identified by
its strong generator, which is `i` times the self-adjoint closure.
-/

namespace OMA.S_mo_295752

open MeasureTheory
open scoped SchwartzMap FourierTransform InnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (E d))

noncomputable def bracket {d : ℕ} (x : E d) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

def HasSymbolEstimates {d : ℕ} (a : E d × E d → ℂ) : Prop :=
  ContDiff ℝ ⊤ a ∧
    ∃ μ m : ℝ, ∀ j k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ x ξ : E d,
        ‖iteratedFDeriv ℝ j
            (fun y : E d => iteratedFDeriv ℝ k (fun η : E d => a (y, η)) ξ) x‖ ≤
          C * (bracket x) ^ μ * (bracket ξ) ^ (m - k)

noncomputable def quantize {d : ℕ} (a : E d × E d → ℂ)
    (φ : 𝓢(E d, ℂ)) (x : E d) : ℂ :=
  ∫ ξ : E d, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) *
    a (x, ξ) * (𝓕 φ) ξ

/-- The operator on `L²` with domain the Schwartz functions, acting by the symbol `a`. -/
def HasSchwartzAction {d : ℕ} (A : H d →ₗ.[ℂ] H d) (a : E d × E d → ℂ) : Prop :=
  (∀ v : H d, v ∈ A.domain ↔ ∃ φ : 𝓢(E d, ℂ), φ.toLp 2 volume = v) ∧
    ∀ (φ : 𝓢(E d, ℂ)) (h : φ.toLp 2 volume ∈ A.domain),
      ∃ ψ : 𝓢(E d, ℂ), (∀ x, ψ x = quantize a φ x) ∧
        A ⟨φ.toLp 2 volume, h⟩ = ψ.toLp 2 volume

/-- Strongly continuous unitary group with strong generator `iB`. -/
def GeneratedBy {d : ℕ} (U : ℝ → H d ≃ₗᵢ[ℂ] H d) (B : H d →ₗ.[ℂ] H d) : Prop :=
  (∀ v, U 0 v = v) ∧
    (∀ s t v, U (s + t) v = U s (U t v)) ∧
    (∀ v, Continuous fun t => U t v) ∧
    ∀ v w : H d, HasDerivAt (fun t => U t v) (Complex.I • w) 0 ↔
      ∃ h : v ∈ B.domain, B ⟨v, h⟩ = w

theorem main :
    ∀ (d : ℕ) (a : E d × E d → ℂ) (A : H d →ₗ.[ℂ] H d),
      HasSymbolEstimates a → HasSchwartzAction A a →
      A.IsClosable → IsSelfAdjoint A.closure →
      ∀ U : ℝ → H d ≃ₗᵢ[ℂ] H d, GeneratedBy U A.closure →
        ∀ (t : ℝ) (φ : 𝓢(E d, ℂ)), ∃ ψ : 𝓢(E d, ℂ),
          U t (φ.toLp 2 volume) = ψ.toLp 2 volume := by
  sorry

end OMA.S_mo_295752
