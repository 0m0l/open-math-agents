import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Comparing moment and resolvent methods for empirical spectral measures

Source: https://mathoverflow.net/questions/303960 (Iliyo)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

We quantify both the disadvantage asked about in the body and the reverse
direction asked about in the comments. Nick Cook's answer points out the
local scale advantage (see also Benaych-Georges and Knowles, arXiv:1601.04055).
We give explicit worst-case separations in terms of moment budget, minimum
height and accuracy. These concern information available at finite resolution,
not a universal comparison of running times or a semicircle law.

Use the eigenvalue formulas in the question. A finite real family is
literally the spectrum with multiplicities of the real diagonal Hermitian
matrix with those entries. Thus the examples are also point-mass random
matrix models, or can be randomly conjugated without changing any statistic.
-/

open Complex
noncomputable section
namespace OMA.S_mo_303960

variable {ι : Type} [Fintype ι]

def moment (a : ι → ℝ) (k : ℕ) : ℝ :=
  (∑ i, (a i)^k) / Fintype.card ι

def resolvent (a : ι → ℝ) (z : ℂ) : ℂ :=
  (Fintype.card ι : ℝ)⁻¹ • (∑ i, ((a i : ℂ) - z)⁻¹)

/-- Even on [0,1] any finite moment budget misses arbitrarily large
resolvent differences at small heights. The spectra are fixed before
asking for an arbitrarily large discrepancy. -/
def LocalSeparation : Prop :=
  ∀ d : ℕ, ∃ (ι : Type) (_ : Fintype ι) (x y : ι → ℝ),
    Fintype.card ι = 2^d ∧
    (∀ i, x i ∈ Set.Icc (0:ℝ) 1 ∧ y i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ k ≤ d, moment x k = moment y k) ∧
    ∀ M δ : ℝ, 0 < M → 0 < δ → ∃ η : ℝ, 0 < η ∧ η < δ ∧
      M < ‖resolvent x (η * I) - resolvent y (η * I)‖

/-- At every prescribed positive height floor, even uniform control of
the full complex profile to any positive tolerance fails to control
the second moment. Only one eigenvalue needs changing. -/
def TailSeparation : Prop :=
  ∀ h ε M : ℝ, 0 < h → 0 < ε → 0 < M →
    ∃ (n : ℕ) (x y : Fin n → ℝ) (j : Fin n), (∀ i, i ≠ j → x i = y i) ∧
      moment y 2 + M < moment x 2 ∧
      ∀ z : ℂ, h ≤ z.im → ‖resolvent x z - resolvent y z‖ < ε

theorem main : LocalSeparation ∧ TailSeparation := by
  sorry

end OMA.S_mo_303960
