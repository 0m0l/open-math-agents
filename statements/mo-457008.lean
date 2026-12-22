import Mathlib

/-!
https://mathoverflow.net/questions/457008

For circle white noise, do the means of a norm-dominated nonlinear map of the
Fourier projections converge to the mean of its extension by zero outside
L²? The characteristic functional exp(−‖f‖²) gives independent real Gaussian
coordinates of variance two in the orthonormal basis consisting of the constant
and successive cosine and sine pairs. We use this joint coordinate law and
identify real L² with square-summable coefficients. The cutoff through frequency
N keeps 2N+1 coordinates. Integrability makes each Bochner mean well-defined.
The conclusion asks even for weak convergence, tested by continuous linear
functionals. The MathOverflow question has no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_457008
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

abbrev H := lp (fun _ : ℕ => ℝ) 2

def white : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 2)

def cutoff (n : ℕ) (x : ℕ → ℝ) : H :=
  ∑ i ∈ Finset.range (2*n+1), lp.single 2 i (x i)

def extended (F : H → H) (x : ℕ → ℝ) : H := by
  classical
  exact if hx : Memℓp x 2 then F ⟨x,hx⟩ else 0

theorem main : ∀ F : H → H, (∀ v, ‖F v‖ ≤ ‖v‖) →
    (∀ n, Integrable (fun x => F (cutoff n x)) white) →
    Integrable (extended F) white → ∀ ℓ : H →L[ℝ] ℝ,
    Tendsto (fun n => ℓ (∫ x, F (cutoff n x) ∂white)) atTop
      (𝓝 (ℓ (∫ x, extended F x ∂white))) := by sorry

end
end OMA.S_mo_457008
