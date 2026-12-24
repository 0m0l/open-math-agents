import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A sharp weight threshold for a standing wave on the half-strip

Source: https://mathoverflow.net/questions/382356
Credit: @thatoneguy006

In the interval (0, π) with zero lateral data, the standing wave below
is a nonzero solution. Its weighted H¹ norm on the positive half-strip
is finite exactly for the exponents below −1/2. Thus these exponents
allow nonuniqueness when weighted membership is the only condition at
infinite time.
-/

open MeasureTheory Real Set

namespace OMA.S_mo_382356

noncomputable def standing (t x : ℝ) : ℝ := sin t * sin x

noncomputable def timeWeight (δ t : ℝ) : ℝ := (1 + t ^ 2) ^ δ

noncomputable def waveOp (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => deriv (fun r => u r x) s) t -
    deriv (fun z => deriv (u t) z) x

noncomputable def sliceEnergy (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..π, u t x ^ 2 + (deriv (fun s => u s x) t) ^ 2 + (deriv (u t) x) ^ 2

theorem main :
    (∀ t x, waveOp standing t x = 0) ∧
    (∀ t, standing t 0 = 0 ∧ standing t π = 0) ∧ standing (π / 2) (π / 2) ≠ 0 ∧
    (∀ t, sliceEnergy standing t = (π / 2) * (1 + sin t ^ 2)) ∧
    (∀ δ, IntegrableOn (fun t => timeWeight δ t * sliceEnergy standing t) (Ioi 0) ↔
      δ < -(1 / 2)) := by
  sorry

end OMA.S_mo_382356

