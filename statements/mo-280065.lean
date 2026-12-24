import Mathlib

/-!
# Degenerate Beltrami equations and the inverse Lehto condition

Source: https://mathoverflow.net/questions/280065
Credit: @Cameron-Lyons

We answer the question about Lehto's condition in the update. It is not
preserved by inversion, even with substantially stronger integrability of
the forward distortion than in the David condition. We determine the
transition in a family of maps on the entire plane, equal to the identity
outside the disk. Both directions really do solve degenerate Beltrami
equations. In general the complex coefficient is NOT simply composed
with the inverse. It is the distortion that obeys this rule.

The defining integral is in logarithmic radius t = −log ρ, so dρ/ρ = −dt.
Divergence at small radii means nonintegrability on every sufficiently
late tail (equivalently every positive tail). At each center our circular
averages are continuous at all sufficiently small positive radii. The
functions being integrated are nonnegative there.

For a continuous map C¹ off the origin we write the real differential
as h ↦ a h + a μ conj h. The two coefficients are required to be locally
integrable. This gives the Sobolev interpretation as well, since almost
every horizontal and vertical line avoids the exceptional point. The
limit of |μ| at the puncture gives essential supremum one.
-/

namespace OMA.S_mo_280065

open Set Filter Function MeasureTheory
open scoped Real Topology ComplexConjugate

noncomputable section

def angular (K : ℂ → ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  ∫ θ in Icc (0:ℝ) (2*π), K (z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I))

def lehtoAt (K : ℂ → ℝ) (z : ℂ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ¬ IntegrableOn (fun t => (angular K z t)⁻¹) (Ioi A)

def lehto (K : ℂ → ℝ) : Prop :=
  LocallyIntegrable K volume ∧ ∀ z, lehtoAt K z

def solutionWith (f : ℂ → ℂ) (K : ℂ → ℝ) : Prop :=
  Continuous f ∧ (∀ z, 1 ≤ ‖z‖ → f z = z) ∧
  ∃ a μ : ℂ → ℂ, LocallyIntegrable a volume ∧ LocallyIntegrable (fun z => a z * μ z) volume ∧
    ContinuousOn a {0}ᶜ ∧ ContinuousOn μ {0}ᶜ ∧
    Tendsto (fun z => ‖μ z‖) (𝓝[≠] 0) (𝓝 1) ∧
    ∀ z, z ≠ 0 → a z ≠ 0 ∧ ‖μ z‖ < 1 ∧
      K z = (1 + ‖μ z‖) / (1 - ‖μ z‖) ∧
      DifferentiableAt ℝ f z ∧
      ∀ h : ℂ, fderiv ℝ f z h = a z * h + a z * μ z * conj h

def expMoment (K : ℂ → ℝ) (q : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ LocallyIntegrable (fun z => Real.exp (c * (K z) ^ q)) volume

def tlog (z : ℂ) := -Real.log ‖z‖

def stretch (P : ℝ → ℝ) (z : ℂ) :=
  (Real.exp (tlog z - P (tlog z)) : ℂ) * z

def forward (p t : ℝ) := if t ≤ 0 then t else (1+p*t) ^ p⁻¹ - 1
def backward (p t : ℝ) := if t ≤ 0 then t else ((1+t) ^ p - 1) / p

def Kf (p : ℝ) (z : ℂ) := (1+p*max 0 (tlog z)) ^ ((p-1)/p)
def Kg (p : ℝ) (z : ℂ) := (1+max 0 (tlog z)) ^ (p-1)

theorem main :
    ∀ p : ℝ, 1 < p →
      let f := stretch (forward p)
      let g := stretch (backward p)
      LeftInverse g f ∧ RightInverse g f ∧
      solutionWith f (Kf p) ∧ solutionWith g (Kg p) ∧
      (∀ z, Kg p z = Kf p (g z)) ∧
      expMoment (Kf p) (p/(p-1)) ∧ expMoment (Kg p) (1/(p-1)) ∧
      lehto (Kf p) ∧ LocallyIntegrable (Kg p) volume ∧
      (∀ z, z ≠ 0 → lehtoAt (Kg p) z) ∧
      (lehtoAt (Kg p) 0 ↔ p ≤ 2) ∧ (lehto (Kg p) ↔ p ≤ 2) := by
  sorry

end

end OMA.S_mo_280065
