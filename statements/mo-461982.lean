import Mathlib

/-!
# The logarithmic endpoint term in a singularly perturbed integral

Source: https://mathoverflow.net/questions/461982

The coefficient integrals in a direct Taylor expansion diverge at zero.
For positive ε, integrate the rational kernel twice by parts against exp(-t)
before expanding. The result isolates ε log ε and leaves an integrable
remainder whose limit follows from dominated convergence. The logarithmic
moment of the exponential density is Γ'(1) = -γ. This gives the expansion
through order ε without evaluating the original integral in special functions.
Compare the endpoint subtraction in Giorgio Metafune's answer at the source.
-/

namespace OMA.S_mo_461982

open Real Set MeasureTheory Filter
open scoped Topology

noncomputable section

def value (e : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), e*exp (-t)/(t^2+e^2)

def remainder (e t : ℝ) : ℝ :=
  exp (-t) * (-(t/e)*arctan (e/t) - log (t^2+e^2)/2)

theorem main :
    (∀ e ∈ Ioc (0:ℝ) 1, IntegrableOn (remainder e) (Ioi 0) ∧
      value e = π/2 + e*log e + e*(∫ t in Ioi (0:ℝ), remainder e t)) ∧
    Tendsto (fun e => (value e-π/2-e*log e)/e) (𝓝[>] 0)
      (𝓝 (eulerMascheroniConstant-1)) := by
  sorry

end
end OMA.S_mo_461982
