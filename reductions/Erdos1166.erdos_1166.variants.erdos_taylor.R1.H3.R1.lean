import OMAReductions.R_Erdos1166_erdos_1166_variants_erdos_taylor_R1

/-!
# Reduction of the Erdős–Taylor lower-bound step to Dembo–Peres–Rosen–Zeitouni
Credit: @

Step `H3` of the merged reduction `Erdos1166.erdos_1166.variants.erdos_taylor.R1` asks for
a.e. `ω` and eventually all `n`,
`(1/(4π) − ε) (log n)^2 ≤ maxLocalTime X n ω`.
The solved theorem `dembo_peres_rosen_zeitouni` gives the sharper a.e. limit
`maxLocalTime X n ω / (log n)^2 → 1/π`, and `1/π > 1/(4π)`, so it implies the step.

`H1` is the DPRZ limit, `H2` its lower-bound consequence.
-/

open MeasureTheory Filter
open scoped ProbabilityTheory Topology Real ENNReal
open Erdos1165 Erdos1166

namespace OMA.R_Erdos1166_erdos_1166_variants_erdos_taylor_R1_H3_R1

/-- Dembo–Peres–Rosen–Zeitouni: the maximum local time is asymptotically `(log n)^2 / π`. -/
def H1 : Prop :=
  ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}, IsSimpleRandomWalkSteps X →
    ∀ᵐ ω, Tendsto (fun n : ℕ ↦ (maxLocalTime X n ω : ℝ) / Real.log n ^ 2) atTop (𝓝 (1 / π))

/-- The limit `1/π` gives the weaker lower bound `1/(4π) − ε`. -/
def H2 : Prop :=
  (∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}, IsSimpleRandomWalkSteps X →
    ∀ᵐ ω, Tendsto (fun n : ℕ ↦ (maxLocalTime X n ω : ℝ) / Real.log n ^ 2) atTop (𝓝 (1 / π))) →
  ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}, IsSimpleRandomWalkSteps X → ∀ ε : ℝ, 0 < ε →
    ∀ᵐ ω, ∀ᶠ n : ℕ in atTop,
      (1 / (4 * π) - ε) * Real.log n ^ 2 ≤ maxLocalTime X n ω

theorem main : H1 → H2 →
    OMA.R_Erdos1166_erdos_1166_variants_erdos_taylor_R1.H3 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos1166_erdos_1166_variants_erdos_taylor_R1_H3_R1
