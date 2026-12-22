import Mathlib

/-!
# The Wiener-Ito-Segal duality transform on n-particle vectors (Hermite polynomials)
Source: https://mathoverflow.net/questions/164739

The asker knows the transform only on exponential vectors and asks how it acts on vectors
supported on a fixed number of particles. The classical answer: for a unit vector `h` of the
one-particle space `H`, the n-particle vector `h^{⊗n}` is sent to the Hermite polynomial
`He_n(W(h))` of the Gaussian variable `W(h)` (the n-th Wiener chaos), and this is an isometry
up to the factor `n!`. Precisely, for an isonormal Gaussian process `W` on a real Hilbert
space `H` (centered jointly Gaussian family with `E[W(h) W(g)] = ⟪h, g⟫`) and unit vectors
`h, g` we prove
`E[He_n(W h) He_m(W g)] = n! ⟪h, g⟫^n` if `n = m` and `0` otherwise.
Since `⟪h^{⊗n}, g^{⊗n}⟫ = ⟪h, g⟫^n`, this says that `h^{⊗n} ↦ He_n(W h)/√(n!)` preserves
inner products and different particle numbers are orthogonal.
-/

namespace OMA.S_mo_164739

open MeasureTheory ProbabilityTheory Polynomial

theorem main : ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (W : H → Ω → ℝ), IsGaussianProcess W P →
    (∀ h, ∫ ω, W h ω ∂P = 0) →
    (∀ h g, ∫ ω, W h ω * W g ω ∂P = inner ℝ h g) →
    ∀ (h g : H), ‖h‖ = 1 → ‖g‖ = 1 → ∀ n m : ℕ,
      ∫ ω, aeval (W h ω) (hermite n) * aeval (W g ω) (hermite m) ∂P
        = if n = m then (n.factorial : ℝ) * (inner ℝ h g) ^ n else 0 := by
  sorry

end OMA.S_mo_164739
