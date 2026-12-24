import Mathlib

/-!
# Density of squares of radial eigenfunctions

MathOverflow question 299256 asks whether, for every fixed angular frequency on the
unit disc, orthogonality to the squares of all Neumann radial modes forces a
continuous real function on `[0,1]` to vanish.

The universal assertion is false at angular frequency `k = 0`. Mathlib has no Bessel
function, so `besselJ0` uses the standard power series for the Bessel function of the
first kind of order zero (DLMF 10.2.2, https://dlmf.nist.gov/10.2.E2).
The outward normal derivative on the unit circle is the radial derivative at
`r = 1`. Thus the theorem tests every mode `J₀(b * r)` with `b ≥ 0` whose
derivative vanishes there, including the constant mode `b = 0`.
Rescaling a mode multiplies its squared integral by a constant, so the choice
of mode normalization is immaterial. The integral is with respect to `dr`,
as in the question.

The theorem gives a function continuous and nonzero on the specified interval
that annihilates every such square. The other angular frequencies and the
Dirichlet variant are outside its scope. The live post has no answers or comments,
and no published source for this counterexample was found.

https://mathoverflow.net/questions/299256
-/

namespace OMA.S_mo_299256

noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-((x / 2) ^ 2)) ^ n / (n.factorial : ℝ) ^ 2

theorem main :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) ∧
      (∃ r ∈ Set.Icc (0 : ℝ) 1, g r ≠ 0) ∧
      ∀ b : ℝ, 0 ≤ b → deriv (fun r : ℝ => besselJ0 (b * r)) 1 = 0 →
        (∫ r in (0 : ℝ)..1, (besselJ0 (b * r)) ^ 2 * g r) = 0 := by
  sorry

end OMA.S_mo_299256
