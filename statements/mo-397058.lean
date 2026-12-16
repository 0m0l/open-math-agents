import Mathlib

/-!
# Uniform boundedness for a weak elliptic eigenfunction on Euclidean space

MathOverflow question by Student. <https://mathoverflow.net/questions/397058>

In dimension `n ≥ 3`, we use the function realization of homogeneous `H¹`: the function
lies in `L^(2n/(n-2))` and has a weak gradient in `L²`. This is the completion of smooth
compactly supported functions in the gradient norm, represented in the critical Sobolev
space. The weak gradient identity is tested against every smooth compactly supported scalar
function in every constant direction. The test functions have actual classical derivatives.

All `Lᵖ` conditions and integrals use Euclidean Lebesgue measure. The equation uses the
Dirichlet form against the same test functions, and `MemLp u ∞ volume` asks for essential
boundedness. The coefficient is real and may have either sign, as in the stated hypotheses.
-/

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_397058

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsTest {n : ℕ} (φ : Space n → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ ∧ HasCompactSupport φ

def HasWeakGradient {n : ℕ} (u : Space n → ℝ) (du : Space n → Space n) : Prop :=
  ∀ (v : Space n) (φ : Space n → ℝ), IsTest φ →
    (∫ x, u x * fderiv ℝ φ x v) = -(∫ x, inner ℝ (du x) v * φ x)

theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (u ρ : Space n → ℝ) (du : Space n → Space n) (lam : ℝ),
      0 < lam → MemLp ρ (ENNReal.ofReal ((n : ℝ) / 2)) volume → MemLp ρ ⊤ volume →
      MemLp u (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))) volume →
      MemLp du 2 volume → HasWeakGradient u du →
      (∀ φ : Space n → ℝ, IsTest φ →
        (∫ x, inner ℝ (du x) (gradient φ x)) = lam * (∫ x, ρ x * u x * φ x)) →
      MemLp u ⊤ volume := by
  sorry

end OMA.S_mo_397058
