import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Mellin transform of the Bessel function `Y_n` of order `n ≥ 2` (MathOverflow 424317)

For an integer `n ≥ 0`, let `J_n` and `Y_n` be the Bessel functions of the first and second kind
(DLMF 10.2.2 and 10.8.1), and define the meromorphic function
`f_n(z) = -(1 / π) 2^{z - 1} cos((z - n) π / 2) Γ((z + n) / 2) Γ((z - n) / 2)`.

For `n ∈ {0, 1}`, the classical Mellin integral `M[Y_n; z] = ∫_0^∞ t^{z - 1} Y_n(t) dt` equals
`f_n(z)` on the vertical strip `n < Re(z) < 3 / 2`. For `n ≥ 2`, that strip is empty, and the
Mellin transform is defined by splitting at `t = 1` and analytically continuing each piece:
`M[Y_n; z] = M[Y_n χ_{(0, 1)}; z] + M[Y_n χ_{(1, ∞)}; z] = F₁(z) + F₂(z)`, where `F₁` continues
`∫_0^1 t^{z - 1} Y_n(t) dt` from `Re(z) > n` and `F₂` continues `∫_1^∞ t^{z - 1} Y_n(t) dt` from
`Re(z) < 3 / 2`.

MathOverflow 424317 asks for a closed form of `M[Y_n; z]` and its relation to `f_n(z)` for `n ≥ 2`:
for every `n ≥ 2`, `F₁` extends meromorphically to `ℂ` (holomorphically outside
`{n - 2k : k ∈ ℕ}`), `F₂` extends to an entire function on `ℂ`, and `F₁(z) + F₂(z) = f_n(z)` holds
for all `z ∉ {n - 2k : k ∈ ℕ}` without any correction term.

Reference: https://mathoverflow.net/questions/424317
-/

namespace OMA.S_mo_424317

/-- Bessel function of the first kind `J_n(t)` of nonnegative integer order `n` (DLMF 10.2.2). -/
noncomputable def besselJ (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial * (n + k).factorial : ℕ) : ℝ) * (t / 2) ^ (n + 2 * k)

/-- Bessel function of the second kind `Y_n(t)` of nonnegative integer order `n` for `t > 0`
(Hankel–Weber series, DLMF 10.8.1). -/
noncomputable def besselY (n : ℕ) (t : ℝ) : ℝ :=
  (2 / Real.pi) * (Real.log (t / 2) + Real.eulerMascheroniConstant) * besselJ n t -
    (1 / Real.pi) *
      ∑ k ∈ Finset.range n,
        (((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
          (t / 2) ^ ((2 * (k : ℤ)) - (n : ℤ)) -
    (1 / Real.pi) *
      ∑' k : ℕ,
        (-1 : ℝ) ^ k * (((harmonic k : ℚ) : ℝ) + ((harmonic (n + k) : ℚ) : ℝ)) /
          ((k.factorial * (n + k).factorial : ℕ) : ℝ) * (t / 2) ^ (n + 2 * k)

/-- The closed-form candidate `f_n(z)` from MathOverflow 424317. -/
noncomputable def besselYMellinFormula (n : ℕ) (z : ℂ) : ℂ :=
  -(1 / (Real.pi : ℂ)) * (2 : ℂ) ^ (z - 1) *
    Complex.cos ((z - (n : ℂ)) * (Real.pi : ℂ) / 2) *
    Complex.Gamma ((z + (n : ℂ)) / 2) * Complex.Gamma ((z - (n : ℂ)) / 2)

/-- The discrete pole set `{n - 2k : k ∈ ℕ}` of the analytically continued Mellin transform. -/
def besselYMellinPoles (n : ℕ) : Set ℂ :=
  {z | ∃ k : ℕ, z = (n : ℂ) - 2 * (k : ℂ)}

/-- Closed-form evaluation of the truncated-and-continued Mellin transform `M[Y_n; z]` for all
integers `n ≥ 2` (MathOverflow 424317). -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ F₁ F₂ : ℂ → ℂ,
        DifferentiableOn ℂ F₁ (besselYMellinPoles n)ᶜ ∧
        (∀ z : ℂ, MeromorphicAt F₁ z) ∧
        (∀ z : ℂ, (n : ℝ) < z.re →
          F₁ z = ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (z - 1) * (besselY n t : ℂ)) ∧
        Differentiable ℂ F₂ ∧
        (∀ z : ℂ, z.re < (3 : ℝ) / 2 →
          Filter.Tendsto
            (fun R : ℝ => ∫ t in Set.Ioc (1 : ℝ) R, (t : ℂ) ^ (z - 1) * (besselY n t : ℂ))
            Filter.atTop (nhds (F₂ z))) ∧
        ∀ z : ℂ, z ∉ besselYMellinPoles n → F₁ z + F₂ z = besselYMellinFormula n z := by
  sorry

end OMA.S_mo_424317
