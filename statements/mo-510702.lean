import Mathlib

/-!
# Entropy density along Ising Glauber dynamics

For nearest-neighbor ferromagnetic Ising heat-bath dynamics on the integer lattice, the
specific relative entropy of a translation-invariant initial law evolved to time t,
relative to any translation-invariant Gibbs law at the same inverse temperature, tends
to zero. The statement includes the low-temperature regime with multiple Gibbs laws.

Source: https://mathoverflow.net/questions/510702
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_510702

open Filter MeasureTheory Set
open scoped BigOperators Topology

abbrev Site (d : ℕ) := Fin d → ℤ

abbrev Configuration (d : ℕ) := Site d → Bool

def spin (s : Bool) : ℝ := if s then 1 else -1

/-- Sum over the 2d nearest neighbors of a site. -/
noncomputable def field {d : ℕ} (σ : Configuration d) (i : Site d) : ℝ :=
  ∑ j : Fin d, (spin (σ (i + Pi.single j 1)) + spin (σ (i - Pi.single j 1)))

/-- The probability of resampling a plus spin at i. -/
noncomputable def plusProb {d : ℕ} (β : ℝ) (σ : Configuration d) (i : Site d) : ℝ :=
  1 / (1 + Real.exp (-2 * β * field σ i))

noncomputable def resample {d : ℕ} (β : ℝ) (i : Site d)
    (f : Configuration d → ℝ) (σ : Configuration d) : ℝ :=
  plusProb β σ i * f (Function.update σ i true) +
    (1 - plusProb β σ i) * f (Function.update σ i false)

def cylinder {d : ℕ} (S : Finset (Site d)) (f : (↥S → Bool) → ℝ)
    (σ : Configuration d) : ℝ :=
  f (fun i => σ i)

def shiftInvariant {d : ℕ} (μ : Measure (Configuration d)) : Prop :=
  ∀ a : Site d, Measure.map (fun σ i => σ (i + a)) μ = μ

/-- The single-site Gibbs specification, tested against every cylinder function. -/
def isGibbs {d : ℕ} (β : ℝ) (ν : Measure (Configuration d)) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ (i : Site d) (S : Finset (Site d)) (f : (↥S → Bool) → ℝ),
      (∫ σ, resample β i (cylinder S f) σ ∂ν) = ∫ σ, cylinder S f σ ∂ν

/-- The forward equation for the rate-one heat-bath dynamics on cylinder functions. -/
def isGlauberEvolution {d : ℕ} (β : ℝ) (μ : ℝ → Measure (Configuration d)) : Prop :=
  (∀ t ≥ 0, IsProbabilityMeasure (μ t)) ∧
    ∀ (t : ℝ), 0 ≤ t → ∀ (S : Finset (Site d)) (f : (↥S → Bool) → ℝ),
      HasDerivWithinAt (fun s => ∫ σ, cylinder S f σ ∂μ s)
        (∫ σ, (∑ i ∈ S, (resample β i (cylinder S f) σ - cylinder S f σ)) ∂μ t)
        (Ici 0) t

noncomputable def box (d n : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) n)

noncomputable def marginalMass {d : ℕ} (μ : Measure (Configuration d))
    (S : Finset (Site d)) (η : ↥S → Bool) : ℝ :=
  (μ {σ | ∀ i : ↥S, σ i = η i}).toReal

/-- Relative entropy of the two box marginals per lattice site. A Gibbs reference
has positive mass on every finite spin configuration at finite temperature. -/
noncomputable def boxEntropy {d : ℕ} (μ ν : Measure (Configuration d)) (n : ℕ) : ℝ :=
  (∑ η : ↥(box d n) → Bool,
    let p := marginalMass μ (box d n) η
    let q := marginalMass ν (box d n) η
    p * Real.log (p / q)) / (box d n).card

theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (β : ℝ), 0 < β →
      ∀ (μ : ℝ → Measure (Configuration d)) (ν : Measure (Configuration d)),
        shiftInvariant (μ 0) → isGlauberEvolution β μ →
        shiftInvariant ν → isGibbs β ν →
        ∃ I : ℝ → ℝ,
          (∀ t ≥ 0, Tendsto (boxEntropy (μ t) ν) atTop (𝓝 (I t))) ∧
          Tendsto I atTop (𝓝 0) := by
  sorry

end OMA.S_mo_510702
