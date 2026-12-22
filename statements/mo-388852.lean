import Mathlib

/-!
# Logarithmic singularity of the Green function of the flat 2-torus
Source: https://mathoverflow.net/questions/388852

The asker needs: for `G_x(y) = - ∑_{p ∈ 2πℤ² \ {0}} e^{i p (x-y)} / |p|²`, the function
`F(x,y) = G_x(y) - (1/2π) ln d(x,y)` is bounded uniformly when `y` is near `x`.

Write `z = x - y = (a, b)` and `p = 2π (k₁, k₂)`, so `p·z = 2π(k₁ a + k₂ b)` and `|p|² = 4π²(k₁²+k₂²)`.
The series is only conditionally convergent (it is the Fourier series of a function with a
logarithmic singularity), so it is understood as the Gaussian (Abel) regularised limit
`lim_{ε → 0+} - ∑_{k ≠ 0} e^{-ε |p|²} cos(p·z) / |p|²`; the imaginary parts `sin(p·z)` cancel
between `k` and `-k`, so only the cosine is kept.

Claim: there is an absolute constant `C` such that for every `z = (a,b)` with `0 < |z| ≤ 1/4`
the regularised limit `L(z)` exists and `|L(z) - (1/2π) ln |z|| ≤ C`.
-/

namespace OMA.S_mo_388852

open Real Filter

theorem main : ∃ C : ℝ, ∀ a b : ℝ, 0 < a ^ 2 + b ^ 2 → a ^ 2 + b ^ 2 ≤ 1 / 16 → ∃ L : ℝ,
    Tendsto (fun ε : ℝ => -∑' k : {k : ℤ × ℤ // k ≠ 0},
      Real.exp (-ε * (4 * π ^ 2 * (((k.1.1 : ℝ)) ^ 2 + ((k.1.2 : ℝ)) ^ 2))) *
        Real.cos (2 * π * ((k.1.1 : ℝ) * a + (k.1.2 : ℝ) * b)) /
        (4 * π ^ 2 * (((k.1.1 : ℝ)) ^ 2 + ((k.1.2 : ℝ)) ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
    |L - Real.log (Real.sqrt (a ^ 2 + b ^ 2)) / (2 * π)| ≤ C := by
  sorry

end OMA.S_mo_388852
