import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Markov chain approximates a fractional diffusion

Source: https://mathoverflow.net/questions/262960
Credit: @yhay81

A centered Gaussian process with covariance `R(s, t)` satisfies the Markov property if and only
if its covariance satisfies the factorization identity `R(s, u) * R(t, t) = R(s, t) * R(t, u)`
for all `0 < s < t < u`. For fractional Brownian motion `W^H` with Hurst index `H ∈ (0, 1)`,
the covariance is `R_H(s, t) = (1/2) * (s^(2H) + t^(2H) - |t - s|^(2H))`.

We prove that for `H ∈ (0, 1)`, `R_H` satisfies the Gaussian Markov covariance factorization
for all `0 < s < t < u` if and only if `H = 1/2` (standard Brownian motion). Thus fractional
Brownian motion is non-Markovian for every `H ∈ (0, 1) \ {1/2}`, obstructing approximation by
a 1D continuous-time Markov chain.
-/

namespace OMA.S_mo_262960

noncomputable def fbmCov (H s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (s ^ (2 * H) + t ^ (2 * H) - |t - s| ^ (2 * H))

theorem main :
    ∀ H : ℝ, 0 < H → H < 1 →
      ((∀ s t u : ℝ, 0 < s → s < t → t < u →
          fbmCov H s u * fbmCov H t t = fbmCov H s t * fbmCov H t u) ↔ H = 1 / 2) := by
  sorry

end OMA.S_mo_262960
