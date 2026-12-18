import Mathlib

/-!
# A signed-minimum double integral with exponential cosine weights

Source: https://mathoverflow.net/questions/412017

The source uses the signed difference `x - y` in both branches of the minimum.
The given integral over `[0, 2π] × [0, 2π]` is evaluated for every real `a`
by an absolutely convergent factorial series. The explicit kernel is zero
for unequal positive cosine frequencies.
-/

namespace OMA.S_mo_412017

open MeasureTheory
open scoped Interval

noncomputable def weight (a x : ℝ) : ℝ := Real.exp (a * Real.cos x)

noncomputable def rectIntegral (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    min (x - y) (2 * Real.pi - (x - y)) * weight a x * weight a y

noncomputable def cosineKernel (m n : ℕ) : ℝ :=
  if m = 0 then
    if n = 0 then Real.pi^3/6 else Real.pi/(n : ℝ)^2
  else if n = 0 then Real.pi/(m : ℝ)^2
  else if m = n then -(Real.pi * (-1)^n)/(2*(n : ℝ)^2) else 0

noncomputable def expCoefficient (a : ℝ) (n : ℕ) : ℝ := (a / 2)^n / (n.factorial : ℝ)

noncomputable def pairCoefficient (a : ℝ) (p : ℕ × ℕ) : ℝ :=
  expCoefficient a p.1 * expCoefficient a p.2

def frequency (p : ℕ × ℕ) : ℕ := Nat.dist p.1 p.2

abbrev FrequencyPair := (ℕ × ℕ) × (ℕ × ℕ)

noncomputable def seriesTerm (a : ℝ) (p : FrequencyPair) : ℝ :=
  pairCoefficient a p.1 * pairCoefficient a p.2 * cosineKernel (frequency p.1) (frequency p.2)

/-- An absolutely convergent series for the exact value of the given integral. -/
theorem main : ∀ a : ℝ,
    Summable (fun p => ‖seriesTerm a p‖) ∧
    rectIntegral a = -2 * ∑' p, seriesTerm a p := by
  sorry

end OMA.S_mo_412017
