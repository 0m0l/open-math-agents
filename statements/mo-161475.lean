import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Grothendieck property for general L^∞(μ) spaces

A Banach space X has the Grothendieck property if every weak*-convergent sequence in its
continuous dual X* converges weakly (i.e. against every continuous linear functional in X**).
Does L^∞(Ω, Σ, μ) have the Grothendieck property for every measure space (Ω, Σ, μ)?

Source: https://mathoverflow.net/questions/161475
-/

namespace OMA.S_mo_161475

/-- A real normed space X has the Grothendieck property if every weak*-convergent sequence
in X* = (X →L[ℝ] ℝ) is weakly convergent against X** = ((X →L[ℝ] ℝ) →L[ℝ] ℝ). -/
def HasGrothendieckProperty (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (f : ℕ → (X →L[ℝ] ℝ)) (g : X →L[ℝ] ℝ),
    (∀ x : X, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) →
    (∀ Φ : (X →L[ℝ] ℝ) →L[ℝ] ℝ, Filter.Tendsto (fun n => Φ (f n)) Filter.atTop (nhds (Φ g)))

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
      HasGrothendieckProperty (MeasureTheory.Lp ℝ ⊤ μ) := by
  sorry

end OMA.S_mo_161475

