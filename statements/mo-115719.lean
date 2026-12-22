import Mathlib

namespace OMA.S_mo_115719

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped unitInterval

/-- https://mathoverflow.net/questions/115719 asks whether the conditional probability
of a Brownian motion staying above an independent Brownian path minus one is at
least an inverse power of the time horizon with probability tending to one.
We use the independent-increment and Brownian-bridge construction of standard
Brownian motion. Successive intervals have lengths 1,4,16,... . On each interval
the increment in units of its standard deviation is a standard Gaussian, and the
independent bridge is a centered Gaussian continuous function on the unit interval
with covariance min(s,t)-st. Subtracting the linear interpolant of its endpoint
values enforces exact pinning even off a null set. Clock and path below give the
physical time and height at a fraction of each interval. The inner measure in
chance is over a fresh independent trajectory, leaving the barrier fixed.
There was no posted answer on MathOverflow.
Credit: @mjkang-estrella -/
abbrev Bridge := C(unitInterval,ℝ)
instance : MeasurableSpace Bridge := borel Bridge
instance : BorelSpace Bridge := ⟨rfl⟩

abbrev Block := ℝ × Bridge
abbrev Sample := ℕ → Block

noncomputable def law (ν : Measure Bridge) [IsProbabilityMeasure ν] : Measure Sample :=
  Measure.infinitePi fun _ : ℕ => (gaussianReal 0 1).prod ν

noncomputable def clock (j : ℕ) (t : unitInterval) : ℝ := (∑ i ∈ range j, (4:ℝ)^i)+4^j*(t:ℝ)

noncomputable def pin (b : Bridge) (t : unitInterval) : ℝ :=
  b t-((1-(t:ℝ))*b 0+(t:ℝ)*b 1)

noncomputable def path (s : Sample) (j : ℕ) (t : unitInterval) : ℝ :=
  (∑ i ∈ range j, (2:ℝ)^i*(s i).1)+2^j*((t:ℝ)*(s j).1+pin (s j).2 t)

noncomputable def chance (ν : Measure Bridge) [IsProbabilityMeasure ν] (T : ℝ) (w : Sample) : ℝ :=
  (law ν).real {v | ∀ j t, clock j t≤T → path w j t-1≤path v j t}

theorem main : ∀ (ν : Measure Bridge) [IsGaussian ν], (∫ b : Bridge, b ∂ν)=0 →
    (∀ s t : unitInterval, covariance (fun b : Bridge => b s) (fun b => b t) ν=min (s:ℝ) (t:ℝ)-(s:ℝ)*t) →
    ∃ A : ℕ, 0<A ∧ Tendsto (fun T : ℝ => (law ν).real {w | (T^A)⁻¹≤chance ν T w}) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_115719
