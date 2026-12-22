import Mathlib

/-!
# A uniform bound in the spectral estimate for traveling fronts

Corrado Lattanzio, Corrado Mascia, Ramón G. Plaza, and Chiara Simeoni,
*Spectral stability of traveling fronts for nonlinear hyperbolic equations
of bistable type*, Lemma 10, equation (67).
https://arxiv.org/abs/1802.08750

The rational expression with a Euclidean length in its numerator is uniformly
bounded on the right half-plane away from the strip of small imaginary parts.
We write the positive cutoff as c₀ throughout.
-/

namespace OMA.S_arxiv_1802_08750

noncomputable def spectralRatio (A B : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + A * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) / ((1 + B * p.1) * |p.2|)

theorem main : ∀ (A B c₀ : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) (hB : 0 < B)
    (hc : 0 < c₀),
    sSup (spectralRatio A B '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ c₀ ≤ |p.2|}) ≤
      A + 1 / c₀ := by
  sorry

end OMA.S_arxiv_1802_08750
