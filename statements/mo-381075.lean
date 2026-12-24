import Mathlib

/-!
# A proposed iterated logarithm law for the Dirichlet eta function

Source: https://mathoverflow.net/questions/381075 (Vincent Granville)
Credit: @samuelkahessay

We take the explicit liminf proposal in “My question”, with σ fixed as
t tends to infinity. The title and the author's clarification in the
comments restrict σ to (0.6, 0.9). The positive constant may depend on σ.
We use the ordinary ordered partial sums at μ = 0, since the Dirichlet
series is only conditionally convergent here. The sign convention for
the imaginary part does not affect the modulus.
-/

namespace OMA.S_mo_381075

open Filter Topology

noncomputable def partialEta (σ t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 N, (-1 : ℂ) ^ (n + 1) * (n : ℂ) ^ (-(σ : ℂ) - t * Complex.I)

theorem main : ∀ σ : ℝ, 0.6 < σ → σ < 0.9 →
    ∃ η : ℝ → ℂ, (∀ t, Tendsto (partialEta σ t) atTop (𝓝 (η t))) ∧
      ∃ c : ℝ, 0 < c ∧
        liminf (fun t : ℝ => ‖η t‖ / Real.sqrt (Real.log (Real.log t))) atTop = c := by
  sorry

end OMA.S_mo_381075
