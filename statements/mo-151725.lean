import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Kernel and symbol of a pseudodifferential operator determine each other

Source: https://mathoverflow.net/questions/151725 (question "Schwartz kernel of a
pseudodifferential operator with singular symbols"), the only answer. The answer says that,
with the classical quantization, the kernel of the operator with symbol `a(x, ξ)` is
`k(x, y) = F₂a(x, y - x)`, where `F₂` is the Fourier transformation in the second variable, and
that the symbol is recovered from the kernel by
`a(x, ξ) = ∫ F₂a(x, z) e^{2iπ z·ξ} dz = ∫ k(x, x + z) e^{2iπ z·ξ} dz`,
so that the relation between kernel and symbol is reversible (the answer writes `dξ` in the
last two integrals; the variable of integration is `z`).

Conventions matched to Mathlib: `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with its inner product
`⟪z, ξ⟫` and volume. The Fourier transformation in the second variable uses the answer's
normalization `F₂a(x, z) = ∫ e^{-2iπ z·ξ} a(x, ξ) dξ` (as in the answer's Wigner function).
The classical quantization `(Op a)u(x) = ∫∫ e^{2iπ (x - y)·ξ} a(x, ξ) u(y) dy dξ` has kernel
`k(x, y) = ∫ e^{2iπ (x - y)·ξ} a(x, ξ) dξ`; part (1) records that this is `F₂a(x, y - x)`.

The answer works with tempered distributions and weak integrals. Stated here: the case of a
symbol that is a function, with `a(x, ·)` continuous and integrable and `F₂a(x, ·)` integrable
for every `x`, where all integrals are Lebesgue integrals:
(1) `k(x, y) = F₂a(x, y - x)`; (2) `a(x, ξ) = ∫ k(x, x + z) e^{2iπ z·ξ} dz`.

Credit: @yhay81

Not stated: the distributional version for `a ∈ 𝒮'(ℝ²ⁿ)`, the claim that the Wigner function of
two Schwartz functions is a Schwartz function, the examples (identity, Hilbert transform,
parametrix of the Laplacian), and the question's own request for regularity results on the
kernel of operators with singular symbols.
-/

namespace OMA.S_mo_151725

open MeasureTheory

/-- `ℝⁿ` with its Euclidean inner product. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Fourier transformation in the second variable: `F₂a(x, z) = ∫ e^{-2iπ z·ξ} a(x, ξ) dξ`. -/
noncomputable def F2 {n : ℕ} (a : E n → E n → ℂ) (x z : E n) : ℂ :=
  ∫ ξ, Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) * a x ξ

/-- The kernel of the classical quantization of `a`:
`k(x, y) = ∫ e^{2iπ (x - y)·ξ} a(x, ξ) dξ`. -/
noncomputable def kernel {n : ℕ} (a : E n → E n → ℂ) (x y : E n) : ℂ :=
  ∫ ξ, Complex.exp (↑(2 * Real.pi * inner ℝ (x - y) ξ) * Complex.I) * a x ξ

theorem main :
    ∀ (n : ℕ) (a : E n → E n → ℂ),
      (∀ x, Continuous (a x)) → (∀ x, Integrable (a x)) → (∀ x, Integrable (F2 a x)) →
        (∀ x y, kernel a x y = F2 a x (y - x)) ∧
        (∀ x ξ, a x ξ =
          ∫ z, kernel a x (x + z) *
            Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I)) := by
  sorry

end OMA.S_mo_151725
