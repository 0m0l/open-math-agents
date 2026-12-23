import Mathlib

/-!
# Logarithmic savings in a weighted summatory convolution

Source: https://mathoverflow.net/questions/369865
Credit: Q_p (MathOverflow question).

The full logarithmic saving in F survives convolution. Split the
sum at √x. On the first part log(x/d) is comparable to log x, and
partial summation makes the series of |a_d|/d summable. On the
second part its tail is O(x^(-1/4)), which absorbs any fixed
logarithmic power. The factor log(2t) expresses the hypothesis
uniformly down to t = 1; for sequence arguments this only regularizes
the bound at the finitely many small inputs.
-/

namespace OMA.S_mo_369865

noncomputable def scale (c t : ℝ) : ℝ :=
  t / Real.rpow (Real.log (2 * t)) c

noncomputable def convolution (a : ℕ → ℂ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, a d * F (x / d)

theorem main :
    ∀ c : ℝ, 1 < c →
      ∃ K : ℝ, 0 < K ∧
        ∀ (A B : ℝ) (a : ℕ → ℂ) (F : ℝ → ℂ), 0 ≤ A → 0 ≤ B →
          (∀ n : ℕ, (∑ d ∈ Finset.Icc 1 n, ‖a d‖) ≤ A * Real.sqrt n) →
          (∀ t : ℝ, 1 ≤ t → ‖F t‖ ≤ B * scale c t) →
          ∀ x : ℝ, 2 ≤ x → ‖convolution a F x‖ ≤ K * A * B * scale c x := by
  sorry

end OMA.S_mo_369865
