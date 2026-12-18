import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise kernel bounds for a strongly elliptic polynomial resolvent

Source: https://mathoverflow.net/questions/120278
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

For a real nonzero spectral parameter, the resolvent kernel has the power,
logarithmic, or bounded estimate at the origin given by the polynomial degree.
It is smooth away from the origin and rapidly decreasing there at infinity.
The test pairing uses the positive Fourier phase without a normalization
factor, as in the source integral.
-/

namespace OMA.S_mo_120278

open MeasureTheory Set
open scoped ContDiff SchwartzMap InnerProductSpace

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def polynomialValue {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (ξ : Space n) : ℝ :=
  MvPolynomial.eval (fun j => ξ j) P

/-- Strong ellipticity of a real polynomial, stated as coercivity at large
frequency. This is equivalent to positivity of its principal homogeneous
part on the unit sphere. -/
def StronglyElliptic {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Prop :=
  0 < P.totalDegree ∧ ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ ξ : Space n,
    R ≤ ‖ξ‖ → c * ‖ξ‖ ^ P.totalDegree ≤ polynomialValue P ξ

def resolventSymbol {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (lam : ℝ) (ξ : Space n) : ℂ :=
  1 / ((lam : ℂ) - Complex.I * (polynomialValue P ξ : ℂ))

def positiveFourierTest {n : ℕ} (φ : 𝓢(Space n, ℂ)) (ξ : Space n) : ℂ :=
  ∫ x : Space n, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * φ x

def localBound (m d : ℕ) (r : ℝ) : ℝ :=
  if m < d then r ^ ((m : ℝ) - (d : ℝ)) else
    if m = d then 1 + |Real.log r| else 1

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (P : MvPolynomial (Fin n) ℝ), StronglyElliptic P →
      ∀ lam : ℝ, lam ≠ 0 → ∃ K : Space n → ℂ,
        Integrable K ∧ ContDiffOn ℝ ∞ K ({0}ᶜ) ∧
        (∀ φ : 𝓢(Space n, ℂ),
          (∫ x : Space n, K x * φ x) =
          ∫ ξ : Space n, resolventSymbol P lam ξ * positiveFourierTest φ ξ) ∧
        (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : Space n, x ≠ 0 → ‖x‖ ≤ 1 →
          ‖iteratedFDeriv ℝ k K x‖ ≤ C * localBound P.totalDegree (n + k) ‖x‖) ∧
        (∀ k N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
          ‖iteratedFDeriv ℝ k K x‖ ≤ C / ‖x‖ ^ N) ∧
        (∀ k : ℕ, n + k < P.totalDegree → ContDiff ℝ k K) := by
  sorry

end

end OMA.S_mo_120278
