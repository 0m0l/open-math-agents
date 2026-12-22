import Mathlib

/-!
# Impossibility of making a Poisson-growing 1D lattice constant by deterministic time change

Source: https://mathoverflow.net/questions/424611
Credit: @dr-jun

What is stated: in the growing 1D lattice model `N_t = N_0 + Ntilde_t` where the lattice size
increases according to a Poisson process `Ntilde_t` of positive rate `rate > 0`, no
deterministic change of time `τ : NNReal → NNReal` taking at least two distinct values can
make the lattice size `N_{τ(t)}` almost surely constant across all `t`.

-/

namespace OMA.S_mo_424611

open MeasureTheory

/-- No nonconstant deterministic time change can render a Poisson-growing lattice size
almost surely constant. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (rate : ℝ) (_hrate : 0 < rate) (initial : ℕ) (arrivals : Ω → NNReal → ℕ)
      (_hlaw : ∀ (t : NNReal) (k : ℕ),
        μ {ω | arrivals ω t = k} =
          ENNReal.ofReal (Real.exp (-(rate * (t : ℝ))) *
            (rate * (t : ℝ)) ^ k / (k.factorial : ℝ)))
      (τ : NNReal → NNReal) (_hτ : ∃ s t : NNReal, τ s ≠ τ t),
      ¬ (∀ᵐ ω ∂μ, ∀ s t : NNReal,
          initial + arrivals ω (τ s) = initial + arrivals ω (τ t)) := by
  sorry

end OMA.S_mo_424611
