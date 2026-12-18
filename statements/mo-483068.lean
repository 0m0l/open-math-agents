import Mathlib

/-!
# Problem (b) of "Three optimization problems of uncertainty principle/Paley-Wiener type"
Source: https://mathoverflow.net/questions/483068

The asker considers even `phi : R -> R` supported in `[-1,1]` with `phi 0 = 1 = sup |phi|` and
Fourier transform in `L^1`, and asks (part (b)) to minimize `int_0^infty F(x) dx`, which equals
`int_0^infty t * phihat(t) dt` (here `F(x) = int_x^infty phihat`).

We use the standard convention `phihat(t) = int phi(x) exp(-2 pi i x t) dx` (Mathlib's `𝓕`).
Claim (full answer to (b)): the infimum of `int_0^infty t * phihat(t) dt` over all admissible `phi`
is exactly `1 / (2 pi^2)`; it is a lower bound for every admissible `phi`, and it is approached
(not attained) by admissible `phi`.  Admissible means: `phi` continuous (the representative of an
even function whose Fourier transform is integrable), even, supported in `[-1,1]`, `|phi| <= 1`,
`phi 0 = 1`, `phihat` integrable and `t * phihat t` integrable (so that the quantity in (b)
is a genuine Lebesgue integral).  The `L^1`, `L^2` conditions on `phi` are automatic, and
`phihat in L^2` follows from Plancherel.
-/

open scoped FourierTransform

namespace OMA.S_mo_483068

open MeasureTheory Set

/-- Admissible functions for problem (b). -/
def Admissible (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ (∀ x, φ (-x) = φ x) ∧ Function.support φ ⊆ Icc (-1) 1 ∧ (∀ x, |φ x| ≤ 1) ∧
    φ 0 = 1 ∧ Integrable (𝓕 (fun x => (φ x : ℂ))) ∧
    Integrable (fun t : ℝ => (t : ℂ) * 𝓕 (fun x => (φ x : ℂ)) t)

theorem main :
    (∀ φ : ℝ → ℝ, Admissible φ →
      1 / (2 * Real.pi ^ 2) ≤ ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re) ∧
    (∀ ε : ℝ, 0 < ε → ∃ φ : ℝ → ℝ, Admissible φ ∧
      ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re < 1 / (2 * Real.pi ^ 2) + ε) := by
  sorry

end OMA.S_mo_483068
