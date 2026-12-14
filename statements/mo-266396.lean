import Mathlib

/-!
# A subgaussian counterexample to Gordon's expected min-max comparison

Source: https://mathoverflow.net/questions/266396

The Gaussian and subgaussian arrays are the same linear image of three
independent standard Gaussians and three independent random signs, respectively.
Every linear functional of the sign array has the Gaussian variance as its
subgaussian variance proxy. In particular the arrays have identical covariances,
and the increment hypothesis from Talagrand's comparison holds with a universal
constant. The two rows are opposite, so their min-max is the difference of the
absolute values of two linear forms. These forms have identical Gaussian laws;
on the sign cube their absolute first moments are 5 and 4. For the probability
comparison in Gordon's theorem, a second two-by-two construction realizes an
interval of positive length as the simultaneous row event. The sign law puts
mass one half in the interval while the Gaussian mass can be arbitrarily small,
even when the Gaussian thresholds are scaled by any fixed positive constant.
-/

namespace OMA.S_mo_266396

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

abbrev Sample := Fin 3 → ℝ
abbrev Array₂ := Fin 2 → Fin 2 → ℝ

noncomputable def signLaw : Measure ℝ :=
  bernoulliMeasure (-1) 1 ⟨(1 / 2 : ℝ), by norm_num⟩

instance : IsProbabilityMeasure signLaw := by
  unfold signLaw
  infer_instance

noncomputable def cube (ρ : Measure ℝ) : Measure Sample :=
  Measure.pi (fun _ : Fin 3 => ρ)

instance (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (cube ρ) := by
  unfold cube
  infer_instance

noncomputable def matrix (a b : ℝ) : Array₂ :=
  ![![b + a, b - a], ![-(b + a), -(b - a)]]

noncomputable def process (flip : Bool) (x : Sample) : Array₂ :=
  if flip then matrix (3 * x 1 + 4 * x 2) (5 * x 0)
  else matrix (5 * x 0) (3 * x 1 + 4 * x 2)

noncomputable def minmax (x : Array₂) : ℝ :=
  min (max (x 0 0) (x 0 1)) (max (x 1 0) (x 1 1))

noncomputable def project (w x : Array₂) : ℝ :=
  ∑ i, ∑ j, w i j * x i j

noncomputable def intervalProcess (t : ℝ) : Array₂ := matrix t (2 * t)

noncomputable def thresholds (l u : ℝ) : Array₂ := ![![3 * l, l], ![-(3 * u), -u]]

def rowEvent (cutoffs : Array₂) : Set ℝ :=
  {t | ∀ i, ∃ j, cutoffs i j ≤ intervalProcess t i j}

/-- In both directions of comparison there is a two-by-two counterexample.
Matching the variance of every linear functional is equivalent to matching
the covariance matrices of the centered processes. The moment generating
function bound holds for every such functional with its exact variance.
The interval example also defeats the tail comparison with multiplicative
constants on both probabilities and thresholds. -/
theorem main : ∀ flip : Bool,
    (∀ w : Array₂, let p := fun x => project w (process flip x)
      (∫ x, p x ∂cube signLaw) = 0 ∧
      HasSubgaussianMGF p (Var[p; cube signLaw]).toNNReal (cube signLaw) ∧
      HasLaw p (gaussianReal 0 (Var[p; cube signLaw]).toNNReal) (cube (gaussianReal 0 1))) ∧
    (∫ x, minmax (process flip x) ∂cube signLaw) = (if flip then -1 else 1) ∧
    (∫ x, minmax (process flip x) ∂cube (gaussianReal 0 1)) = 0 ∧
    (∀ w : Array₂, let p := fun t => project w (intervalProcess t)
      (∫ t, p t ∂signLaw) = 0 ∧
      HasSubgaussianMGF p (Var[p; signLaw]).toNNReal signLaw ∧
      HasLaw p (gaussianReal 0 (Var[p; signLaw]).toNNReal) (gaussianReal 0 1)) ∧
    (∀ C c : ℝ, 0 < C → 0 < c → ∃ l u : ℝ, l < 1 ∧ 1 < u ∧
      C * (gaussianReal 0 1).real (rowEvent (thresholds (c * l) (c * u))) <
        signLaw.real (rowEvent (thresholds l u))) := by sorry

end OMA.S_mo_266396
