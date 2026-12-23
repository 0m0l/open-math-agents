import Mathlib

/-!
# Uncertainty principle redux

Source: https://mathoverflow.net/questions/285670
Credit: @bufoproover

Fix real numbers `T > 0` and `0 < σ < 1`. Vary both `0 < δ < 1` and the
continuous function `g : [0, ∞) → ℝ`. Require `g(x) = 1` for
`0 ≤ x ≤ 1 - δ`, `g(x) = 0` for `x ≥ 1 + δ`, and
`g(1 - t) = 1 - g(1 + t)` for `0 ≤ t ≤ δ`. The description in terms of a
symmetric derivative does not impose differentiability. In Lean, `g` is
represented by a function on `ℝ`, with its values at negative inputs ignored.

Let `G` be the Mellin transform of `g`, viewed as complex-valued for the
transform. Let `ε` be the maximum of `|σ + it| |G(σ + it)|` over real
`t ≥ T`. Only cutoffs for which this maximum exists and `ε ≠ 1` contribute
a value; the maximum is not replaced by a supremum, and `ε < 1` is not
required.

How small can the integral of `|g(t)|²` from `1` to `1 + δ`, divided by
`(1 - ε)²`, be, and can a nice function attain the minimum? The source
expects a positive infimum. For the quotient as written, the statement
below gives the infimum as zero and asserts that no admissible function
attains it, so no separate regularity convention for nice is needed.
-/

namespace OMA.S_mo_285670

open Set MeasureTheory

def Admissible (δ : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧
    ContinuousOn g (Ici 0) ∧
    (∀ x ∈ Icc 0 (1 - δ), g x = 1) ∧
    (∀ x ∈ Ici (1 + δ), g x = 0) ∧
    (∀ t ∈ Icc 0 δ, g (1 - t) = 1 - g (1 + t))

noncomputable def spectralValue (σ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  ‖s‖ * ‖mellin (fun x : ℝ => (g x : ℂ)) s‖

noncomputable def quotientValues (T σ : ℝ) : Set ℝ :=
  {q | ∃ (δ : ℝ) (g : ℝ → ℝ) (ε : ℝ),
    Admissible δ g ∧
      IsGreatest (spectralValue σ g '' Ici T) ε ∧
      ε ≠ 1 ∧
      q = (∫ t in (1 : ℝ)..(1 + δ), |g t| ^ (2 : ℕ) ∂volume) /
        (1 - ε) ^ (2 : ℕ)}

theorem main :
    ∀ (T σ : ℝ), 0 < T → 0 < σ → σ < 1 →
      IsGLB (quotientValues T σ) 0 ∧ 0 ∉ quotientValues T σ := by
  sorry

end OMA.S_mo_285670
