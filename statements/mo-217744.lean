import Mathlib

/-!
Source: https://mathoverflow.net/questions/217744

The question asks for the Blumenthal–Getoor index of the symmetric Student
density proportional to (1 + x²)^(-(ν+1)/2), for every ν > 0. We use its
normal-gamma construction in precisely this scale. With G of gamma shape ν/2
and rate one and Z an independent standard normal, the random variable is
Z / √(2G). Indeed, the conditional density given G = u is proportional to
√u exp(-u x²), and integrating against the gamma density gives the stated
power of 1 + x². We use the characteristic-exponent definition of the index.
Symmetry makes the exponent even, so positive frequencies tending to infinity
suffice in place of absolute frequencies tending to infinity.
Already answered at the source, in a comment: there is no posted answer, but a
comment notes that the characteristic function is proportional to
K_{ν/2}(√ν |t|) |t|^{ν/2}, so the characteristic exponent grows roughly like
|t| and the index should be one. This pair is a checked proof of that answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_217744

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable def studentLaw (ν : ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => p.2 / Real.sqrt (2*p.1))
    ((gammaMeasure (ν/2) 1).prod (gaussianReal 0 1))

noncomputable def exponent (ν t : ℝ) : ℝ :=
  -Real.log ‖charFun (studentLaw ν) t‖

theorem main : ∀ ν : ℝ, 0 < ν →
    sInf {p : ℝ | 0 < p ∧ Tendsto (fun t : ℝ => exponent ν t / t^p)
      atTop (𝓝 0)} = 1 := by
  sorry

end OMA.S_mo_217744
