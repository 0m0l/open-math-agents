import Mathlib

/-!
# Signed coherent-state integrals

Source: https://mathoverflow.net/questions/262106

The choice of orthonormal basis is immaterial, so we work in any complex Hilbert
space with a Hilbert basis indexed by the natural numbers. Positivity is equivalent
to a test on Gaussian-weighted squares of polynomials. In particular, ordinary
probability measures suffice. Finite total variation suffices for all the other
operator properties, with trace equal to total signed mass. Nonnegativity of the
absolutely continuous part is neither sufficient nor necessary: the examples
use two atoms and disjoint radial regions, respectively. A finite diagonal
moment condition also gives a sufficient criterion for a compactly supported
tempered distribution, independently of the cutoff used near its support.
-/

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace SchwartzMap ComplexConjugate ENNReal ContDiff

namespace OMA.S_mo_262106

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def coeff (z : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) * z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)

/-- The normalized coherent vector with the prescribed coordinates in the given basis. -/
def coherent (b : HilbertBasis ℕ ℂ H) (z : ℂ) : H :=
  ∑' n, coeff z n • b n

def kernel (b : HilbertBasis ℕ ℂ H) (z : ℂ) : H →L[ℂ] H :=
  rankOne ℂ (coherent b z) (coherent b z)

def average (b : HilbertBasis ℕ ℂ H) (μ : Measure ℂ) : H →L[ℂ] H :=
  ∫ z, kernel b z ∂μ

/-- Integration through the two finite positive parts of the Jordan decomposition. -/
def signedAverage (b : HilbertBasis ℕ ℂ H) (P : SignedMeasure ℂ) : H →L[ℂ] H :=
  average b P.toJordanDecomposition.posPart - average b P.toJordanDecomposition.negPart

def signedMoment (P : SignedMeasure ℂ) (f : ℂ → ℝ) : ℝ :=
  (∫ z, f z ∂P.toJordanDecomposition.posPart) -
    ∫ z, f z ∂P.toJordanDecomposition.negPart

/-- Positive trace-class criterion: finite sum of diagonal coefficients in a Hilbert basis. -/
def PositiveTraceClass (b : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) : Prop :=
  T.IsPositive ∧ Summable (fun n => (⟪b n, T (b n)⟫_ℂ).re)

/-- A self-adjoint operator is trace class if it is a difference of positive
trace-class operators. This definition is used only for self-adjoint operators. -/
def SelfAdjointTraceClass (b : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) : Prop :=
  ∃ A B, PositiveTraceClass b A ∧ PositiveTraceClass b B ∧ T = A - B

def trace (b : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) : ℝ :=
  ∑' n, (⟪b n, T (b n)⟫_ℂ).re

/-- Positivity tests using finite polynomials, with the factorial normalization
absorbed into the freely chosen polynomial coefficients. -/
def NonnegativeMoments (P : SignedMeasure ℂ) : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ),
    0 ≤ signedMoment P (fun z =>
      ‖∑ n ∈ Finset.range N, conj (coeff z n) * a n‖ ^ 2)

/-- The matrix coefficient of the rank-one coherent projector. -/
def matrixKernel (m n : ℕ) (z : ℂ) : ℂ := coeff z m * conj (coeff z n)

/-- A cutoff makes the coherent matrix coefficients admissible tests on Schwartz space. -/
def cutoffKernel (χ : ℂ → ℂ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (m n : ℕ) : 𝓢(ℂ, ℂ) :=
  (hc.mul_right (f' := matrixKernel m n)).toSchwartzMap (hs.mul (by
    have smooth (j : ℕ) : ContDiff ℝ ∞ fun z => coeff z j := by
      have hnorm : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by
        simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change ContDiff ℝ ∞ (fun z : ℂ =>
          Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z)
        fun_prop
      unfold coeff
      simp only [div_eq_mul_inv]
      change ContDiff ℝ ∞ (fun z : ℂ =>
        Complex.ofRealCLM (Real.exp (-(‖z‖ ^ 2) * (2 : ℝ)⁻¹)) * z ^ j *
          (Real.sqrt (j.factorial : ℝ) : ℂ)⁻¹)
      fun_prop
    change ContDiff ℝ ∞ (fun z =>
      coeff z m * Complex.conjLIE.toContinuousLinearEquiv (coeff z n))
    have hm := smooth m
    have hn := smooth n
    fun_prop))

/-- The localized moment matrix is finite, diagonal, nonnegative and normalized. -/
def FiniteDiagonalMoments (D : 𝓢(ℂ, ℂ) →L[ℂ] ℂ)
    (K : ℕ → ℕ → 𝓢(ℂ, ℂ)) (N : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ w n) ∧ (∑ n ∈ Finset.range N, w n) = 1 ∧
  ∀ m n, D (K m n) = if m = n ∧ n < N then (w n : ℂ) else 0

theorem main :
    (∀ (b : HilbertBasis ℕ ℂ H) (P : SignedMeasure ℂ),
      Integrable (kernel b) P.toJordanDecomposition.posPart ∧
      Integrable (kernel b) P.toJordanDecomposition.negPart ∧
      (∀ x, signedAverage b P x =
        (∫ z, ⟪coherent b z, x⟫_ℂ • coherent b z ∂P.toJordanDecomposition.posPart) -
        ∫ z, ⟪coherent b z, x⟫_ℂ • coherent b z ∂P.toJordanDecomposition.negPart) ∧
      ‖signedAverage b P‖ ≤ P.totalVariation.real Set.univ ∧
      IsSelfAdjoint (signedAverage b P) ∧
      (∀ b', SelfAdjointTraceClass b' (signedAverage b P) ∧
        trace b' (signedAverage b P) = P Set.univ) ∧
      ((signedAverage b P).IsPositive ↔ NonnegativeMoments P) ∧
      (P.toJordanDecomposition.negPart = 0 → (signedAverage b P).IsPositive)) ∧
    (∀ b : HilbertBasis ℕ ℂ H,
      (∃ P : SignedMeasure ℂ, P Set.univ = 1 ∧
        (∀ᵐ z ∂P.totalVariation, z = 0 ∨ z = 1) ∧ ¬ (signedAverage b P).IsPositive) ∧
      (∃ P : SignedMeasure ℂ, P Set.univ = 1 ∧ P.totalVariation ≪ (volume : Measure ℂ) ∧
        (∃ s : Set ℂ, MeasurableSet s ∧ P s < 0) ∧ (signedAverage b P).IsPositive)) ∧
    (∀ (b : HilbertBasis ℕ ℂ H) (D : 𝓢(ℂ, ℂ) →L[ℂ] ℂ) (U : Set ℂ)
        (χ : ℂ → ℂ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (N : ℕ) (w : ℕ → ℝ),
      (∀ z ∈ U, χ z = 1) →
      (∀ f : 𝓢(ℂ, ℂ), (∀ z ∈ U, f z = 0) → D f = 0) →
      FiniteDiagonalMoments D (cutoffKernel χ hc hs) N w →
      ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧
        (∀ b', PositiveTraceClass b' T ∧ trace b' T = 1) ∧
        ∀ (χ' : ℂ → ℂ) (hc' : HasCompactSupport χ') (hs' : ContDiff ℝ ∞ χ'),
          (∀ z ∈ U, χ' z = 1) →
          ∀ m n, ⟪b m, T (b n)⟫_ℂ = D (cutoffKernel χ' hc' hs' m n)) := by sorry

end

end OMA.S_mo_262106
