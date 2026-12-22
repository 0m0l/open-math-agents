import Mathlib

namespace OMA.S_mo_439770

open Complex MeasureTheory Set

/--
https://mathoverflow.net/questions/439770

This is the Mellin integral for the complete elliptic integral in Prudnikov,
Brychkov and Marichev. All complex powers and square roots are principal.
The period average below uses the full angle. For the elliptic modulus k,
the half-angle identity for sine gives the usual quarter-period definition
of K. For the Legendre function of degree n and order zero we use Laplace's
integral with exponent -n-1, using the degree symmetry of P. Its last
argument is a chosen square root of the square of its first argument minus
one; either sign gives the same average. Here it is i a divided by the
radial square root. The parameter a is positive real, while both z and the
Mellin parameter are complex on the regions specified in the question.
The question asks how this tabulated formula can be derived. There is no
posted answer on MathOverflow, but the asker later commented that an answer
was given on Mathematics Stack Exchange (answer 4632164), so a derivation is
already available at the source; this pair checks the formula in Lean on the
full stated range. An earlier comment by Kazuki Okamura caught a typo in the
gamma factors, which the asker corrected; the statement uses the corrected
form.
Credit: @mjkang-estrella
-/
noncomputable def avg (f : ℝ → ℂ) : ℂ :=
  (2*Real.pi)⁻¹ • ∫ t in (0:ℝ)..2*Real.pi, f t

noncomputable def ellipticK (k : ℂ) : ℂ :=
  (Real.pi/2 : ℂ) * avg (fun t => (Complex.sqrt (1-k^2*(1-Real.cos t)/2))⁻¹)

noncomputable def legendreP (n u d : ℂ) : ℂ :=
  avg (fun t => (u+d*Real.cos t)^(-n-1))

theorem main : ∀ (a : ℝ) (z α : ℂ), 0 < a → 0 < z.re → 0 < α.re → α.re < 1 →
    let R := Complex.sqrt ((a:ℂ)^2+z^2)
    let F := fun x : ℝ =>
      let D := Complex.sqrt (((a:ℂ)+x)^2+z^2)
      (x:ℂ)^(α-1)/D * ellipticK (2*(Real.sqrt (a*x):ℂ)/D)
    IntegrableOn F (Ioi 0) ∧
      ∫ x in Ioi 0, F x =
        (Real.sqrt Real.pi:ℂ)/4 * Gamma (α/2) * Gamma ((1-α)/2) *
        R^(α-1) * legendreP (-α) (z/R) (I*a/R) := by
  sorry

end OMA.S_mo_439770
